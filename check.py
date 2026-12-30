"""Independent checks for majority on the eight-by-eight torus."""

from itertools import product

WIDTH = 8
MASK = (1 << WIDTH) - 1
ROW_VALUES = range(MASK + 1)


def cells(row):
    return [(row >> i) & 1 for i in range(WIDTH)]


def local_rule(center, neighbors):
    ones = sum(neighbors)
    return int(ones >= 3 or (ones == 2 and center == 1))


def count_strip_phase():
    """Enumerate both interior rows and factor by independent exterior cells."""
    rows = [cells(row) for row in ROW_VALUES]
    total = 0
    for upper, lower in product(rows, repeat=2):
        ways = 1
        for interior, adjacent, phase in [(upper, lower, 0), (lower, upper, 1)]:
            for i, center in enumerate(interior):
                fixed = [interior[i - 1], interior[(i + 1) % WIDTH], adjacent[i]]
                desired = (i + phase) % 2
                ways *= sum(local_rule(center, fixed + [outside]) == desired
                            for outside in (0, 1))
                if ways == 0:
                    break
            if ways == 0:
                break
        total += ways
    return total


def advance_row(row, above, below):
    return tuple(local_rule(center, [row[i - 1], row[(i + 1) % WIDTH], above, below])
                 for i, center in enumerate(row))


def count_stable_rows(above, below):
    fixed_basin = 0
    for mask in ROW_VALUES:
        current = tuple(cells(mask))
        seen = set()
        while current not in seen:
            seen.add(current)
            following = advance_row(current, above, below)
            if following == current:
                fixed_basin += 1
                break
            current = following
    return fixed_basin


def main():
    one_phase = count_strip_phase()
    assert one_phase == 502_086
    window = 2 * one_phase
    population = 1 << 64
    lower = population - ((1 << 32) - window) ** 2

    stable = {(u, d): count_stable_rows(u, d) for u, d in product((0, 1), repeat=2)}
    assert stable == {(0, 0): 256, (0, 1): 254, (1, 0): 254, (1, 1): 256}
    fixed_basin = 0
    for flags in product((0, 1), repeat=4):
        subtotal = 1
        for left, right in zip(flags, flags[1:] + flags[:1]):
            subtotal *= stable[left, right]
        fixed_basin += subtotal
    assert (lower, fixed_basin) == (8_624_763_437_712_240, 67_652_010_016)

    print(f"Four-row patches producing one prescribed phase: {one_phase:,}")
    print(f"Four-row patches producing either phase: {window:,}")
    print(f"Starts forced into the two-cycle basin: {lower:,}")
    print(f"Starts forced into the fixed-point basin: {fixed_basin:,}")
    print(f"Certified interval for the two-cycle count: {lower:,} to {population-fixed_basin:,}")
    print(f"Probability lower bound: {lower/population:.8%}")


if __name__ == "__main__":
    main()
