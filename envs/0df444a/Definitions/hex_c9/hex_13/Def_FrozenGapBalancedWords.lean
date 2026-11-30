-- Prove2me | Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords
-- name    : FrozenGapBalancedWords
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-28T23:53:12.737709+00:00
-- url     : https://prove2.me/theorems/c913c07e-36c1-5cac-a21a-38466162ff4e
-- title:
--   Frozen-gap affine maps $F_1,F_2$, their word composites, and mechanical words
-- statement:
--   Two affine maps on $\mathbb{Q}$, the strict frozen-gap letters arising from Syracuse valuation packets: $F_1(x)=(2187x+189)/2048$ (that is $3^7x+189$ over $2^{11}$) and $F_2(x)=(59049x+5103)/65536$ ($3^{10}x+5103$ over $2^{16}$). A word over $\{1,2\}$ is a list of booleans (false = letter 1, true = letter 2); `wordMap w` applies the letters of $w$ from left to right. `mech a n r` is the mechanical (cyclically balanced) word of length $n$ with slope $a/n$ and intercept $r$: its $i$-th letter is 2 exactly when $\lfloor((i+1)a+r)/n\rfloor-\lfloor(ia+r)/n\rfloor=1$; varying $r$ gives all rotations.
-- source:
--   Collatz frozen-gap project (private), balanced-word note; method after K. Knight, Collatz high cycles do not exist, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Theorem 3(4).

import Mathlib

namespace BalancedFrozenGap

/-- The two frozen-gap maps: `false` is letter `1`, `true` is letter `2`. -/
def letterMap : Bool → ℚ → ℚ
  | false, x => (2187 * x + 189) / 2048
  | true, x => (59049 * x + 5103) / 65536

/-- The composite map of a word, applying letters from left to right. -/
def wordMap : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => wordMap w (letterMap b x)

/-- The mechanical (cyclically balanced) word of length `n`, slope `a / n` and intercept `r`. -/
def mech (a n r : ℕ) : List Bool :=
  (List.range n).map fun i => decide (((i + 1) * a + r) / n - (i * a + r) / n = 1)

end BalancedFrozenGap


