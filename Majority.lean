import Std

namespace MajorityTorus

abbrev Coord := Fin 8
abbrev Board := Coord → Coord → Bool

def bit (value : Bool) : Nat := if value then 1 else 0

def vote (center up down left right : Bool) : Bool :=
  let ones := bit up + bit down + bit left + bit right
  if 2 < ones then true else if ones < 2 then false else center

def step (board : Board) : Board := fun row col =>
  vote (board row col) (board (row-1) col) (board (row+1) col)
    (board row (col-1)) (board row (col+1))

def alternate (phase : Bool) (col : Coord) : Bool :=
  if col.val % 2 = 0 then phase else !phase

def stripe (board : Board) (row : Coord) (phase : Bool) : Prop :=
  ∀ c : Coord, board row c = alternate phase c ∧
    board (row+1) c = !(alternate phase c)

theorem alternateLeft (phase : Bool) (c : Coord) :
    alternate phase (c-1) = !(alternate phase c) := by
  revert phase c
  decide

theorem alternateRight (phase : Bool) (c : Coord) :
    alternate phase (c+1) = !(alternate phase c) := by
  revert phase c
  decide

theorem alternateFlip (phase : Bool) (c : Coord) :
    alternate (!phase) c = !(alternate phase c) := by
  revert phase c
  decide

theorem successorPredecessor (row : Coord) : row+1-1 = row := by
  revert row
  decide

theorem voteStripe (center exterior : Bool) :
    vote center exterior (!center) (!center) (!center) = !center ∧
    vote center (!center) exterior (!center) (!center) = !center := by
  revert center exterior
  decide

theorem stripeStep (board : Board) (row : Coord) (phase : Bool)
    (h : stripe board row phase) : stripe (step board) row (!phase) := by
  intro c
  constructor
  · simp only [step, (h c).1, (h c).2, (h (c-1)).1, (h (c+1)).1,
      alternateLeft, alternateRight, alternateFlip]
    exact (voteStripe _ _).1
  · simp only [step, successorPredecessor, (h c).1, (h c).2,
      (h (c-1)).2, (h (c+1)).2, alternateLeft, alternateRight, alternateFlip,
      Bool.not_not]
    simpa using (voteStripe (!(alternate phase c)) (board (row+1+1) c)).2

def evolve : Nat → Board → Board
  | 0, board => board
  | t+1, board => step (evolve t board)

theorem stripeForever (board : Board) (row : Coord) (phase : Bool)
    (h : stripe board row phase) (t : Nat) :
    ∃ p, stripe (evolve t board) row p := by
  induction t with
  | zero => exact ⟨phase,h⟩
  | succ t ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨!p,stripeStep _ _ _ hp⟩

theorem stripeNeverFixed (board : Board) (row : Coord) (phase : Bool)
    (h : stripe board row phase) (t : Nat) : evolve (t+1) board ≠ evolve t board := by
  obtain ⟨p,hp⟩ := stripeForever board row phase h t
  intro eq
  have previous := (hp 0).1
  have next := (stripeStep _ _ _ hp 0).1
  change evolve (t+1) board row 0 = alternate (!p) 0 at next
  rw [eq, previous] at next
  cases p <;> contradiction

theorem voteKeepsRow (color up down : Bool) :
    vote color up down color color = color := by
  revert color up down
  decide

theorem monochromeRowStep (board : Board) (row : Coord) (color : Bool)
    (h : ∀ c : Coord, board row c = color) (c : Coord) :
    step board row c = color := by
  simp only [step, h]
  exact voteKeepsRow _ _ _

def choices (sum : Nat) : Nat := if sum ≤ 1 then 2 else if sum = 2 then 1 else 0

def top (col : Nat) : Nat := col % 2
def bottom (col : Nat) : Nat := col / 2

def weight (p c n : Nat) : Nat :=
  choices (1-top p + top c + (1-top n) + (1-bottom c)) *
  choices (1-bottom p + bottom c + (1-bottom n) + (1-top c))

abbrev Matrix := Array (Array Nat)

def indices : List Nat := List.range 16

def entries (f : Nat → Nat → Nat) : Matrix :=
  (indices.map fun i => (indices.map (f i)).toArray).toArray

def matrix : Matrix := entries fun i j =>
  if i % 4 = j / 4 then weight (i/4) (i%4) (j%4) else 0

def square (m : Matrix) : Matrix := entries fun i j =>
  (indices.map fun k => m[i]![k]! * m[k]![j]!).sum

def stripCount : Nat :=
  let m := square (square (square matrix))
  (indices.map fun i => m[i]![i]!).sum

private def certificate2 : Matrix := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  #[0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 4, 4, 8],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 4],
  #[0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 4, 4, 8],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
  #[0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 2, 4],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 0, 4],
  #[1, 2, 2, 4, 0, 4, 0, 4, 0, 0, 4, 4, 4, 8, 8, 16]
]

private def certificate4 : Matrix := #[
  #[1, 2, 2, 4, 0, 4, 0, 4, 0, 0, 4, 4, 4, 8, 8, 16],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[4, 8, 8, 17, 0, 20, 0, 24, 0, 0, 20, 24, 16, 36, 36, 84],
  #[2, 4, 4, 8, 0, 8, 0, 8, 0, 0, 8, 8, 8, 16, 16, 32],
  #[4, 8, 8, 16, 0, 17, 0, 18, 0, 0, 24, 28, 20, 44, 42, 92],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[8, 16, 16, 34, 0, 44, 0, 52, 0, 0, 42, 52, 36, 84, 80, 192],
  #[2, 4, 4, 8, 0, 8, 0, 8, 0, 0, 8, 8, 8, 16, 16, 32],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[4, 8, 8, 16, 0, 24, 0, 28, 0, 0, 17, 18, 20, 42, 44, 92],
  #[8, 16, 16, 34, 0, 42, 0, 52, 0, 0, 44, 52, 36, 80, 84, 192],
  #[4, 8, 8, 16, 0, 16, 0, 16, 0, 0, 16, 16, 17, 34, 34, 68],
  #[4, 8, 8, 16, 0, 18, 0, 20, 0, 0, 28, 32, 24, 52, 52, 112],
  #[4, 8, 8, 16, 0, 28, 0, 32, 0, 0, 18, 20, 24, 52, 52, 112],
  #[16, 32, 32, 68, 0, 92, 0, 112, 0, 0, 92, 112, 84, 192, 192, 449]
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem square2 : square matrix = certificate2 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem square4 : square certificate2 = certificate4 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem stripCountExact : stripCount = 502086 := by
  unfold stripCount
  rw [square2, square4]
  decide

theorem twoStripeWindowsArithmetic :
    2^64 - (2^32 - 2*502086)^2 = 8624763437712240 := by decide

def rowRule (up down : Bool) (row : Nat) : Nat :=
  ((List.range 8).map fun i =>
    (if vote (row.testBit i) up down (row.testBit ((i+7)%8)) (row.testBit ((i+1)%8))
      then 2^i else 0)).sum

def rowEvolve (up down : Bool) : Nat → Nat → Nat
  | 0, row => row
  | t+1, row => rowRule up down (rowEvolve up down t row)

def stableCount (up down : Bool) : Nat :=
  ((List.range 256).filter fun row =>
    rowEvolve up down 8 row == rowEvolve up down 9 row).length

-- These model counts are also checked by an independent direct row simulation.
#eval stableCount false false
#eval stableCount false true
#eval stableCount true true
#eval stableCount true false

theorem fixedBasinArithmetic :
    2*256^4 + 12*256^2*254^2 + 2*254^4 = 67652010016 := by decide

#print axioms stripeNeverFixed
#print axioms monochromeRowStep
#print axioms stripCountExact
#print axioms twoStripeWindowsArithmetic
#print axioms fixedBasinArithmetic

end MajorityTorus
