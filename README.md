# Certified basin bounds for majority on the 8×8 torus

Let N₂ be the number of binary boards that eventually enter a genuine two-cycle under synchronous four-neighbor majority, keeping each cell's current color on a tie. For the labeled 8×8 board with wraparound in both directions, we obtain
$$
8{,}624{,}763{,}437{,}712{,}240
\;\leq\; N_2
\;\leq\;
18{,}446{,}744{,}006{,}057{,}541{,}600.
$$
The lower bound equals approximately 0.04675494% of all $2^{64}$ boards. The previous interval recorded for [TheoremDB P2712](https://theoremdb.org/statements/majority-eight-torus-two-cycle-probability/) had lower endpoint 128 and excluded only 510 starting boards at the upper endpoint. The exact probability remains open. The certified families here cover small fractions of all boards.

## A pattern that keeps flipping

Imagine two adjacent rows of checkerboard colors. If the first starts `01010101`, the second starts `10101010`. Every cell in these two rows has three neighbors of the opposite color within the pair: its horizontal neighbors and the cell across the row boundary. Those three votes force it to flip regardless of the fourth neighbor. After the flip, the pair has the other checkerboard phase, so the argument repeats indefinitely.

Each board is part of a finite symmetric threshold network: adding a self-vote implements retention on a tie. The Goles–Olivos period theorem then says its orbit eventually reaches period one or two. The persisting checkerboard rules out period one.

## Counting boards that form a checkerboard pair after one step

Consider four consecutive rows. The first update of their two interior rows depends only on these four rows. Fix the two interior rows of the starting patch. For each interior cell exactly one exterior-row cell supplies the remaining vote, and that exterior bit is used by only that interior cell. Therefore the number of completing exterior rows is the product over the 16 interior cells of the number of admissible choices for their respective external bits. Summing over the $2^{16}$ initial interior pairs gives **502,086** four-row patches that produce a particular phase. Color complementation gives the same number for the other phase. Their events are disjoint.

There is also a compact transfer calculation for the same integer. At each interior cell represent its starting bit relative to its desired bit, with 0 for agreement and 1 for disagreement. Write $(p,c,n)$ for the adjacent interior columns to the left, at the center, and to the right, each represented by two bits from top to bottom. For the top center cell, the number of disagreeing votes among the four known votes (including the cell itself) is
$$
s= (1-p_{
m top})+c_{
m top}+(1-n_{
m top})+(1-c_{
m bottom}).
$$
Its two horizontal neighbors and the bottom cell have desired bits opposite to its own desired bit, which explains the three subtractions from 1. The bottom center cell has the same formula with top and bottom exchanged. Each external bit has two choices if $s\leq1$, one choice if $s=2$, and zero if $s\geq3$. The two choice counts multiply to a local weight.

The transfer matrix has 16 states, the ordered pairs of consecutive two-bit columns. The transition ((p,c)	o(c,n)) is weighted by the local weight just described. All other transitions have weight zero. The trace of its eighth power sums the product of these weights over the circular sequence of eight columns. The columns are labeled. Each assignment yields exactly one closed walk beginning at the pair corresponding to the chosen column origin, so there is no quotient by rotation.

Use two disjoint windows consisting of rows 0–3 and rows 4–7. Because the windows use disjoint sets of starting bits, the number of boards where at least one succeeds is
$$
 2^{64}-(2^{32}-1{,}004{,}172)^2 = 8{,}624{,}763{,}437{,}712{,}240.
$$
This counts only the stated windows and the first update.

## Counting a guaranteed fixed-point basin

Require rows 0, 2, 4 and 6 to be individually monochromatic. Each such row is permanent because the two horizontal neighbors always support the current color. Each of the four remaining rows then evolves by an independent eight-cell rule, with vertical neighbors frozen.

- If both vertical colors agree, each cell that has their color will keep it, so each row reaches a fixed point. There are 256 permitted initial row patterns.
- If the vertical colors disagree, the row becomes synchronous one-dimensional majority on (left, current, right). An adjacent equal pair is permanent. A cell that flips at both steps of a two-cycle needs both its neighbors to flip as well, so any nonconstant two-cycle must have all eight cells flip. By the period theorem applied to this row, any starting row with a permanent pair therefore reaches a fixed point. The only other starts are the two completely alternating patterns, which flip every round. There are 254 permitted initial row patterns.

Among the sixteen choices for the ordered colors of the four permanent rows, two have zero changes around the circle, twelve have two changes, and two have four changes. Thus at least
$$
 2cdot256^4+12cdot256^2cdot254^2+2cdot254^4=67{,}652{,}010{,}016
$$
initial boards reach a fixed point. Subtract this count from $2^{64}$ for the upper bound.

## Reproduce the checks

Use Lean 4.28.0 with its bundled standard library and Python 3 with no external packages.

```sh
lean -o Majority.olean Majority.lean
python3 check.py
```

Lean proves the checkerboard pair persists and prevents the original torus rule from reaching a fixed point, and that monochromatic rows stay monochromatic. It also proves the transfer calculation yields 502,086 and verifies the arithmetic for both endpoints. The eight-cell row checks are executable computations. The independent Python program enumerates the two interior rows directly, without a transfer matrix, and follows the one-dimensional rows to their eventual states. The mathematical identification of the counted families with board basins, and the classical period theorem, are supplied in the written argument.

## Sources and credit

- [TheoremDB P2712 and its prior bounds](https://theoremdb.org/statements/majority-eight-torus-two-cycle-probability/).
- E. Goles and J. Olivos, [Periodic behaviour of generalized threshold functions](https://doi.org/10.1016/0012-365X(80)90121-1), Discrete Mathematics 30 (1980), 187–189.
- B. Gärtner and A. N. Zehmakan, [Majority rule cellular automata](https://doi.org/10.1016/j.tcs.2021.07.035), Theoretical Computer Science 889 (2021), 41–59. Studies the tie-retaining rule on two-dimensional tori.

Thomas Bezabeh initiated the project. ChatGPT developed the counting argument, prepared and ran the Lean file, and wrote and ran the independent Python checker. Checkerboard oscillation and the threshold-network period theorem are classical. We found no published match for the specific size-eight basin counts in the sources checked. Human review is pending.
