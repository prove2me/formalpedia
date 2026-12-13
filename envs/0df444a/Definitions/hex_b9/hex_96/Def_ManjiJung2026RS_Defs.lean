-- Prove2me | Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
-- name    : ManjiJung2026RS_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:38.863075+00:00
-- url     : https://prove2.me/theorems/b9963685-7b37-5b03-b961-fe59f1561cba
-- title:
--   Golay-Rudin-Shapiro sequence, binary weight, weight polynomials P_n, A(n), L, R, q, K, [q in Z], root counts
-- statement:
--   grs j is the Golay-Rudin-Shapiro sequence: grs 0 = 1, grs(2k) = grs k, grs(2k+1) = (-1)^k grs k. wt j is the sum of the binary digits of j. P n is the real polynomial sum over j < 2^n of grs(j) X^{wt j}. b n = floor(n/2) - floor((n+1)/4) and A n = 2 b n + n mod 2 (natural numbers). L = -3 - 2√2, R = -3 + 2√2, q n = (n+3)/4 as a real, K n = ceil(q n) - 1 as an integer, qInt n = 1 if q n is an integer and 0 otherwise. rootsIn p s is the number of real roots of p in the set s (Set.ncard).
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Introduction and Theorem 1

import Mathlib

/-!
# Definitions for J. Manji-Jung, "The real roots of the Rudin–Shapiro weight polynomials:
proof of a conjecture of Doche and Mendès France" (arXiv:2612.15830)

`P n = ∑_{0 ≤ j < 2^n} GRS(j) y^{wt(j)}`, where `GRS` is the Golay–Rudin–Shapiro sequence
(OEIS A020985) and `wt(j)` is the binary weight (number of ones in the binary expansion) of `j`.
-/

open Polynomial

namespace ManjiJung2026RS

/-- The Golay–Rudin–Shapiro sequence (OEIS A020985): `GRS(0) = 1`, `GRS(2m) = GRS(m)` and
`GRS(2m+1) = (-1)^m GRS(m)`. Equivalently `GRS(j) = (-1)^{e(j)}` where `e(j)` counts the
(possibly overlapping) occurrences of the block `11` in the binary expansion of `j`. -/
def grs : ℕ → ℤ
  | 0 => 1
  | (k + 1) =>
    if (k + 1) % 2 = 0 then grs ((k + 1) / 2) else (-1) ^ ((k + 1) / 2) * grs ((k + 1) / 2)
decreasing_by all_goals omega

/-- The binary weight `wt(j)`: the number of ones in the binary expansion of `j`. -/
def wt (j : ℕ) : ℕ := (Nat.digits 2 j).sum

/-- The Rudin–Shapiro weight polynomial `P_n(y) = ∑_{0 ≤ j < 2^n} GRS(j) y^{wt(j)}`. -/
noncomputable def P (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (2 ^ n), C (grs j : ℝ) * X ^ wt j

/-- `b(n) = ⌊n/2⌋ - ⌊(n+1)/4⌋`. -/
def b (n : ℕ) : ℕ := n / 2 - (n + 1) / 4

/-- `A(n) = 2 b(n) + (n mod 2)`, the closed form of OEIS A285869 used in the paper. -/
def A (n : ℕ) : ℕ := 2 * b n + n % 2

/-- `L = -3 - 2√2`. -/
noncomputable def L : ℝ := -3 - 2 * Real.sqrt 2

/-- `R = -3 + 2√2`. -/
noncomputable def R : ℝ := -3 + 2 * Real.sqrt 2

/-- `q = (n+3)/4`. -/
noncomputable def q (n : ℕ) : ℝ := ((n : ℝ) + 3) / 4

/-- `K = ⌈q⌉ - 1`. -/
noncomputable def K (n : ℕ) : ℤ := ⌈q n⌉ - 1

/-- The Iverson bracket `[q ∈ ℤ]`. -/
noncomputable def qInt (n : ℕ) : ℤ := by
  classical exact if ∃ k : ℤ, q n = k then 1 else 0

/-- The number of distinct real roots of a real polynomial `p` lying in a set `s`. -/
noncomputable def rootsIn (p : ℝ[X]) (s : Set ℝ) : ℕ := Set.ncard {y : ℝ | y ∈ s ∧ p.IsRoot y}

end ManjiJung2026RS


