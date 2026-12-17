-- Prove2me | Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
-- name    : Han2026Stern_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:14:01.577971+00:00
-- url     : https://prove2.me/theorems/8407c3a3-70b0-5bf3-98e0-b0bbcf1d23d1
-- title:
--   Stern's diatomic sequence, Hankel determinants, the series Psi, and the Stern-like sequence
-- statement:
--   stern n is Stern's diatomic sequence: s(0) = 0, s(1) = 1, s(2n) = s(n), s(2n+1) = s(n) + s(n+1); it is computed by a fuelled recursion (fuel n + 1 always suffices, see stern_rec). hankel f n is the Hankel determinant det(f(i+j)) for 0 <= i, j <= n - 1, with hankel f 0 = 1. G is the power series sum of s(n+1) x^n = S(x)/x. psi k is the k-th coefficient of the series Psi defined by 1/G(x) = 1 - x - x^2 + 2 x^3 Psi(x), read off as half of the coefficient of x^(k+3) of 1/G (psi_spec states that this is exact). sternLike n is the n-th coefficient of the Stern-like series G_1(x) = prod_(k>=0) (1 - x^(2^(k+1)) - 2 x^(3 2^k)), computed from the functional equation G_1(x) = (1 - x^2 - 2x^3) G_1(x^2) with G_1(0) = 1 (see sternLike_rec and sternLike_product).
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 1 (definition of s(n), H_n, G), equation (psi), Section 4 (Stern-like sequence)

import Mathlib

/-!
Definitions for G.-N. Han, "Nonvanishing of the Hankel determinants of Stern's diatomic
sequence", arXiv:2612.26228 (2026).
-/

namespace Han2026Stern

/-- Fuelled evaluation of Stern's recursion (structural on the fuel, so the kernel can compute). -/
def sternAux : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | f + 1, n + 2 =>
    if (n + 2) % 2 = 0 then sternAux f ((n + 2) / 2)
    else sternAux f ((n + 2) / 2) + sternAux f ((n + 2) / 2 + 1)

/-- Stern's diatomic sequence: `s 0 = 0`, `s 1 = 1`, `s (2n) = s n`, `s (2n+1) = s n + s (n+1)`
(the recursion is evaluated with fuel `n + 1`, which is always enough; see `stern_rec`). -/
def stern (n : ℕ) : ℤ := sternAux (n + 1) n

/-- The Hankel determinant `H_n(f) = det (f (i + j))_{0 ≤ i, j ≤ n - 1}`; `H_0 = 1`. -/
def hankel (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => f (i.val + j.val)).det

/-- The power series `G(x) = S(x)/x = ∑ s(n+1) x^n`. -/
def G : PowerSeries ℤ := PowerSeries.mk fun n => stern (n + 1)

/-- The coefficients of `Ψ`, defined by `1/G(x) = 1 - x - x^2 + 2 x^3 Ψ(x)`:
`ψ k = [x^(k+3)] (1/G) / 2`. (`G` has constant term `1`, so `1/G` exists in `ℤ[[x]]`.) -/
noncomputable def psi (k : ℕ) : ℤ :=
  PowerSeries.coeff (k + 3) (PowerSeries.invOfUnit G 1) / 2

/-- Fuelled evaluation of the Stern-like recursion. -/
def sternLikeAux : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | f + 1, n + 1 =>
    (if (n + 1) % 2 = 0 then sternLikeAux f ((n + 1) / 2) else 0)
    - (if 2 ≤ n + 1 ∧ (n + 1) % 2 = 0 then sternLikeAux f ((n + 1 - 2) / 2) else 0)
    - 2 * (if 3 ≤ n + 1 ∧ (n + 1 - 3) % 2 = 0 then sternLikeAux f ((n + 1 - 3) / 2) else 0)

/-- The Stern-like sequence: the coefficients of
`G₁(x) = ∏_{k ≥ 0} (1 - x^(2^(k+1)) - 2 x^(3·2^k))`, computed from the functional equation
`G₁(x) = (1 - x^2 - 2x^3) G₁(x^2)` with `G₁(0) = 1` (fuel `n + 1`; see `sternLike_product`). -/
def sternLike (n : ℕ) : ℤ := sternLikeAux (n + 1) n

end Han2026Stern


