-- Prove2me | solution 1 for KissingNumber.kissing_number_four
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T22:15:13.694546+00:00
-- url     : https://prove2.me/submissions/4594564e-809c-43aa-bbfd-30854814d136

import Mathlib
import Theorems.hex_ca.hex_b1.Thm_FourDimCert_certificate_valid
import Definitions.hex_7d.hex_0c.Def_KissingNumberFourThreePointKernel
import Theorems.hex_d5.hex_64.Thm_Kissing4Arithmetic_evaluate_reduced
import Theorems.hex_5a.hex_06.Thm_Kissing4Arithmetic_root_eval_eq_power_basis
import Definitions.hex_77.hex_0a.Def_KissingNumber
import Theorems.hex_93.hex_ba.Thm_LefebvreVariations_kissing_number_four_lower

set_option autoImplicit false

/-!
# The kissing number in dimension four is 24

This port uses the existing 24-cell lower bound and checks the rational
three-point certificate from Alejandro Zarco's Lean formalization with
an independent exact Bernstein subdivision.
https://github.com/alejandrozarco/kissing-number-4/tree/0a7dddef423790c20d77003c923e75c9ae69c162
-/

/-
Copyright 2026 Alejandro Zarco (alejandrozarco)

The solid Gegenbauer and Chebyshev kernel definitions and the two-dimensional
positivity proof are adapted from Alejandro Zarco and Claude Opus 5.5,
The kissing number in dimension 8 is 240 (Apache-2.0).
https://github.com/alejandrozarco/kissing-number-8/blob/2ada7108fbcd802e16f80225fd3b1000c1b12188/lean/Kissing8/Kernel.lean
https://doi.org/10.5281/zenodo.23368500
The license text below also applies to the dimension-eight material.
-/


/-!
# Solid Gegenbauer kernels and positive semidefiniteness, one dimension at a time

The two-point (Delsarte) bound in `ℝ⁸` needs, for `k ≤ 6`, that the Gegenbauer kernel of the sphere `S⁷` is positive
semidefinite: `∑ i j, cᵢ cⱼ C_k(⟪xᵢ, xⱼ⟫) ≥ 0` for unit vectors `xᵢ`. This file sets up the induction on the dimension
that proves it.

* `Zg d k s p q`: the `k!`-scaled solid Gegenbauer kernel of `ℝ^d` (`d ≥ 3`) in `s = ⟪x, x'⟫`, `p = ‖x‖²`,
  `q = ‖x'‖²`, by its three-term recursion. On unit vectors (`p = q = 1`) it is `k!` times the Gegenbauer polynomial
  `C_k^{(d-2)/2}(s)`.
* `Zc m s p q`: the solid Chebyshev kernel of `ℝ²`, `Re((y₀ + i y₁)^m (y₀' - i y₁')^m)` (`Zc_eq_re`).
* `PSD d Z`: the kernel `Z` is positive semidefinite on all finite families of vectors of `ℝ^d` (coordinates
  `Fin d → ℝ`, inner product `dot`).
* `psd_Zc`: the base case in `ℝ²`, a squared modulus.
* `psd_step`: if a kernel of `ℝ^(d+1)` splits, along the first coordinate, as a nonnegative combination of products
  `B(a) B(a') Z_m(y, y')` with kernels `Z_m` that are positive semidefinite on `ℝ^d`, then it is positive
  semidefinite on `ℝ^(d+1)`. The splittings themselves are the generated identities `Kissing8.Addition3` …
  `Kissing8.Addition8`.
-/

namespace Kissing8

open Finset

/-- The solid Chebyshev kernel of `ℝ²` in `s = ⟪y, y'⟫`, `p = ‖y‖²`, `q = ‖y'‖²`. -/
noncomputable def Zc : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, s, _, _ => s
  | m + 2, s, p, q => 2 * s * Zc (m + 1) s p q - (p * q) * Zc m s p q

/-- The standard inner product of coordinate vectors. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ l, u l * v l

/-- `Z` is a positive semidefinite kernel on `ℝ^d`: for all vectors `yᵢ` and weights `cᵢ`,
`∑ i j, cᵢ cⱼ Z(⟪yᵢ, yⱼ⟫, ‖yᵢ‖², ‖yⱼ‖²) ≥ 0`. -/
def PSD (d : ℕ) (Z : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (y : Fin n → Fin d → ℝ) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * Z (dot (y i) (y j)) (dot (y i) (y i)) (dot (y j) (y j))

theorem dot_succ {d : ℕ} (u v : Fin (d + 1) → ℝ) :
    dot u v = u 0 * v 0 + dot (Fin.tail u) (Fin.tail v) := by
  simp [dot, Fin.sum_univ_succ, Fin.tail]

/-- The Chebyshev kernel is the real part of `(z z̄')^m`. -/
theorem Zc_eq_re (m : ℕ) (z z' : ℂ) :
    Zc m (z * (starRingEnd ℂ) z').re (Complex.normSq z) (Complex.normSq z') =
      ((z * (starRingEnd ℂ) z') ^ m).re := by
  set w := z * (starRingEnd ℂ) z' with hw
  have hn : Complex.normSq z * Complex.normSq z' = Complex.normSq w := by
    simp [hw, Complex.normSq_mul, Complex.normSq_conj]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [Zc]
    | 1 => simp [Zc]
    | m + 2 =>
      have h2 : w ^ 2 = ((2 * w.re : ℝ) : ℂ) * w - ((Complex.normSq w : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [pow_two, Complex.normSq_apply] <;> ring
      have key : w ^ (m + 2) = ((2 * w.re : ℝ) : ℂ) * w ^ (m + 1) - ((Complex.normSq w : ℝ) : ℂ) * w ^ m := by
        calc w ^ (m + 2) = w ^ 2 * w ^ m := by ring
          _ = _ := by rw [h2]; ring
      rw [Zc, ih (m + 1) (by omega), ih m (by omega), hn, key, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]

/-- Base case: the Chebyshev kernels are positive semidefinite on `ℝ²`. -/
theorem psd_Zc (m : ℕ) : PSD 2 (Zc m) := by
  intro n y c
  let z : Fin n → ℂ := fun i => ⟨y i 0, y i 1⟩
  let u : Fin n → ℂ := fun i => (c i : ℂ) * z i ^ m
  have hdot : ∀ i j, dot (y i) (y j) = (z i * (starRingEnd ℂ) (z j)).re := by
    intro i j
    simp [dot, Fin.sum_univ_two, z, Complex.mul_re]
  have hns : ∀ i, dot (y i) (y i) = Complex.normSq (z i) := by
    intro i
    simp [dot, Fin.sum_univ_two, z, Complex.normSq_apply]
  have hterm : ∀ i j, c i * c j * Zc m (dot (y i) (y j)) (dot (y i) (y i)) (dot (y j) (y j)) =
      (u i * (starRingEnd ℂ) (u j)).re := by
    intro i j
    rw [hdot, hns, hns, Zc_eq_re]
    simp only [u, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
    rw [show (c i : ℂ) * z i ^ m * ((c j : ℂ) * (starRingEnd ℂ) (z j) ^ m) =
        ((c i * c j : ℝ) : ℂ) * (z i ^ m * (starRingEnd ℂ) (z j) ^ m) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hsum : ∑ i, ∑ j, (u i * (starRingEnd ℂ) (u j)).re =
      Complex.normSq (∑ i, u i) := by
    have h := congrArg Complex.re (Complex.mul_conj (∑ i, u i))
    rw [Complex.ofReal_re] at h
    rw [← h, map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [hterm]
  rw [hsum]
  exact Complex.normSq_nonneg _

/-- Induction step on the dimension: a kernel of `ℝ^(d+1)` that splits along the first coordinate as a
nonnegative combination of products `B(a) B(a') Z_m` of kernels `Z_m` that are positive semidefinite on `ℝ^d` is
positive semidefinite on `ℝ^(d+1)`. -/
theorem psd_step {d K : ℕ} (Z : ℝ → ℝ → ℝ → ℝ) (Zp : ℕ → ℝ → ℝ → ℝ → ℝ) (cf : ℕ → ℝ)
    (B : ℕ → ℝ → ℝ → ℝ) (hc : ∀ m, 0 ≤ cf m) (hp : ∀ m ∈ range (K + 1), PSD d (Zp m))
    (hid : ∀ a a' w P Q, Z (a * a' + w) (a * a + P) (a' * a' + Q) =
      ∑ m ∈ range (K + 1), cf m * B m a (a * a + P) * B m a' (a' * a' + Q) * Zp m w P Q) :
    PSD (d + 1) Z := by
  intro n y c
  set t : Fin n → Fin d → ℝ := fun i => Fin.tail (y i)
  set W : ℕ → Fin n → ℝ := fun m i => c i * B m (y i 0) (dot (y i) (y i))
  have key : ∀ i j, c i * c j * Z (dot (y i) (y j)) (dot (y i) (y i)) (dot (y j) (y j)) =
      ∑ m ∈ range (K + 1), cf m * (W m i * W m j * Zp m (dot (t i) (t j)) (dot (t i) (t i)) (dot (t j) (t j))) := by
    intro i j
    have hi : dot (y i) (y i) = y i 0 * y i 0 + dot (t i) (t i) := dot_succ _ _
    have hj : dot (y j) (y j) = y j 0 * y j 0 + dot (t j) (t j) := dot_succ _ _
    have hij : dot (y i) (y j) = y i 0 * y j 0 + dot (t i) (t j) := dot_succ _ _
    simp only [W]
    rw [hij, hi, hj, hid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hswap : ∀ F : ℕ → Fin n → Fin n → ℝ,
      ∑ i, ∑ j, ∑ m ∈ range (K + 1), F m i j = ∑ m ∈ range (K + 1), ∑ i, ∑ j, F m i j := by
    intro F
    calc ∑ i, ∑ j, ∑ m ∈ range (K + 1), F m i j = ∑ i, ∑ m ∈ range (K + 1), ∑ j, F m i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ m ∈ range (K + 1), ∑ i, ∑ j, F m i j := Finset.sum_comm
  simp_rw [key]
  rw [hswap]
  refine Finset.sum_nonneg fun m hm => ?_
  simp_rw [← Finset.mul_sum]
  exact mul_nonneg (hc m) (hp m hm n t (W m))

end Kissing8

/-
Adapted from Alejandro Zarco and Claude Opus 5.5, The kissing number in dimension 4:
a Lean 4 formalisation with a three-point certificate, Apache-2.0.
https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/lean/Kissing4/Addition.lean
https://doi.org/10.5281/zenodo.23208612
The build-order-only dependency on the nonportable upstream project was removed.
-/

/-! The solid addition theorem on `ℝ³` for degrees `k ≤ 7`, in the normalisation of `Kissing4.Q4`

Generated by `lean/gen/gen_addition4.py` (every identity is first checked with sympy). Do not edit; regenerate.

For `y = (a, b, c)`, `y' = (a', b', c')` the kernel `Zt k`, defined by the recursion of `Kissing4.Q4` in
`w = ⟪y, y'⟫` and `g = ‖y‖² ‖y'‖²`, equals `∑_{m ≤ k} coefK k m · A k m y · A k m y' · Rc m`, where
`Rc m = Re((a + i b)^m (a' - i b')^m)` (Chebyshev recursion), `A k m (a, b, c) = r^(k-m) P_k^(m)(c / r)`
(`P_k` the Legendre polynomial, `r² = a² + b² + c²`; a polynomial in `c` and `r²`) and
`coefK k m = k! · (m = 0 ? 1 : 2 (k-m)! / (k+m)!) ≥ 0`. -/

namespace Kissing4

/-- The `k!`-scaled solid Legendre kernel on `ℝ³`, by the recursion of `Q4`. -/
noncomputable def Zt (a b c a' b' c' : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a * a' + b * b' + c * c'
  | k + 2 => (2 * (k : ℝ) + 3) * (a * a' + b * b' + c * c') * Zt a b c a' b' c' (k + 1)
      - ((k : ℝ) + 1) ^ 2 * ((a ^ 2 + b ^ 2 + c ^ 2) * (a' ^ 2 + b' ^ 2 + c' ^ 2)) * Zt a b c a' b' c' k

/-- `Re((a + i b)^m (a' - i b')^m)`, by the Chebyshev recursion. -/
noncomputable def Rc (a b a' b' : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a * a' + b * b'
  | m + 2 => 2 * (a * a' + b * b') * Rc a b a' b' (m + 1) - (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) * Rc a b a' b' m

/-- The polynomial factors `A k m (a, b, c) = r^(k-m) P_k^(m)(c / r)` for `m ≤ k ≤ 7` (`0` otherwise). -/
noncomputable def Aa : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, 0, _, _, _ => 1
  | 1, 0, _, _, c => c
  | 1, 1, _, _, _ => 1
  | 2, 0, a, b, c => -a^2/2 - b^2/2 + c^2
  | 2, 1, _, _, c => 3*c
  | 2, 2, _, _, _ => 3
  | 3, 0, a, b, c => -3*a^2*c/2 - 3*b^2*c/2 + c^3
  | 3, 1, a, b, c => -3*a^2/2 - 3*b^2/2 + 6*c^2
  | 3, 2, _, _, c => 15*c
  | 3, 3, _, _, _ => 15
  | 4, 0, a, b, c => 3*a^4/8 + 3*a^2*b^2/4 - 3*a^2*c^2 + 3*b^4/8 - 3*b^2*c^2 + c^4
  | 4, 1, a, b, c => -15*a^2*c/2 - 15*b^2*c/2 + 10*c^3
  | 4, 2, a, b, c => -15*a^2/2 - 15*b^2/2 + 45*c^2
  | 4, 3, _, _, c => 105*c
  | 4, 4, _, _, _ => 105
  | 5, 0, a, b, c => 15*a^4*c/8 + 15*a^2*b^2*c/4 - 5*a^2*c^3 + 15*b^4*c/8 - 5*b^2*c^3 + c^5
  | 5, 1, a, b, c => 15*a^4/8 + 15*a^2*b^2/4 - 45*a^2*c^2/2 + 15*b^4/8 - 45*b^2*c^2/2 + 15*c^4
  | 5, 2, a, b, c => -105*a^2*c/2 - 105*b^2*c/2 + 105*c^3
  | 5, 3, a, b, c => -105*a^2/2 - 105*b^2/2 + 420*c^2
  | 5, 4, _, _, c => 945*c
  | 5, 5, _, _, _ => 945
  | 6, 0, a, b, c => -5*a^6/16 - 15*a^4*b^2/16 + 45*a^4*c^2/8 - 15*a^2*b^4/16 + 45*a^2*b^2*c^2/4 - 15*a^2*c^4/2 - 5*b^6/16 + 45*b^4*c^2/8 - 15*b^2*c^4/2 + c^6
  | 6, 1, a, b, c => 105*a^4*c/8 + 105*a^2*b^2*c/4 - 105*a^2*c^3/2 + 105*b^4*c/8 - 105*b^2*c^3/2 + 21*c^5
  | 6, 2, a, b, c => 105*a^4/8 + 105*a^2*b^2/4 - 210*a^2*c^2 + 105*b^4/8 - 210*b^2*c^2 + 210*c^4
  | 6, 3, a, b, c => -945*a^2*c/2 - 945*b^2*c/2 + 1260*c^3
  | 6, 4, a, b, c => -945*a^2/2 - 945*b^2/2 + 4725*c^2
  | 6, 5, _, _, c => 10395*c
  | 6, 6, _, _, _ => 10395
  | 7, 0, a, b, c => -35*a^6*c/16 - 105*a^4*b^2*c/16 + 105*a^4*c^3/8 - 105*a^2*b^4*c/16 + 105*a^2*b^2*c^3/4 - 21*a^2*c^5/2 - 35*b^6*c/16 + 105*b^4*c^3/8 - 21*b^2*c^5/2 + c^7
  | 7, 1, a, b, c => -35*a^6/16 - 105*a^4*b^2/16 + 105*a^4*c^2/2 - 105*a^2*b^4/16 + 105*a^2*b^2*c^2 - 105*a^2*c^4 - 35*b^6/16 + 105*b^4*c^2/2 - 105*b^2*c^4 + 28*c^6
  | 7, 2, a, b, c => 945*a^4*c/8 + 945*a^2*b^2*c/4 - 630*a^2*c^3 + 945*b^4*c/8 - 630*b^2*c^3 + 378*c^5
  | 7, 3, a, b, c => 945*a^4/8 + 945*a^2*b^2/4 - 4725*a^2*c^2/2 + 945*b^4/8 - 4725*b^2*c^2/2 + 3150*c^4
  | 7, 4, a, b, c => -10395*a^2*c/2 - 10395*b^2*c/2 + 17325*c^3
  | 7, 5, a, b, c => -10395*a^2/2 - 10395*b^2/2 + 62370*c^2
  | 7, 6, _, _, c => 135135*c
  | 7, 7, _, _, _ => 135135
  | _, _, _, _, _ => 0

/-- The coefficients `k! · c_{k,m}` for `m ≤ k ≤ 7` (`0` otherwise). -/
noncomputable def coefK : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 2, 0 => 2
  | 2, 1 => 2/3
  | 2, 2 => 1/6
  | 3, 0 => 6
  | 3, 1 => 1
  | 3, 2 => 1/10
  | 3, 3 => 1/60
  | 4, 0 => 24
  | 4, 1 => 12/5
  | 4, 2 => 2/15
  | 4, 3 => 1/105
  | 4, 4 => 1/840
  | 5, 0 => 120
  | 5, 1 => 8
  | 5, 2 => 2/7
  | 5, 3 => 1/84
  | 5, 4 => 1/1512
  | 5, 5 => 1/15120
  | 6, 0 => 720
  | 6, 1 => 240/7
  | 6, 2 => 6/7
  | 6, 3 => 1/42
  | 6, 4 => 1/1260
  | 6, 5 => 1/27720
  | 6, 6 => 1/332640
  | 7, 0 => 5040
  | 7, 1 => 180
  | 7, 2 => 10/3
  | 7, 3 => 1/15
  | 7, 4 => 1/660
  | 7, 5 => 1/23760
  | 7, 6 => 1/617760
  | 7, 7 => 1/8648640
  | _, _ => 0

theorem coefK_nonneg (k m : ℕ) : 0 ≤ coefK k m := by
  unfold coefK
  split <;> norm_num

theorem Zt_addition_0 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 0 = ∑ m ∈ Finset.range 1,
      coefK 0 m * Aa 0 m a b c * Aa 0 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  ring

theorem Zt_addition_1 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 1 = ∑ m ∈ Finset.range 2,
      coefK 1 m * Aa 1 m a b c * Aa 1 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  ring

theorem Zt_addition_2 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 2 = ∑ m ∈ Finset.range 3,
      coefK 2 m * Aa 2 m a b c * Aa 2 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  push_cast
  ring

theorem Zt_addition_3 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 3 = ∑ m ∈ Finset.range 4,
      coefK 3 m * Aa 3 m a b c * Aa 3 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  push_cast
  ring

theorem Zt_addition_4 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 4 = ∑ m ∈ Finset.range 5,
      coefK 4 m * Aa 4 m a b c * Aa 4 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  push_cast
  ring

theorem Zt_addition_5 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 5 = ∑ m ∈ Finset.range 6,
      coefK 5 m * Aa 5 m a b c * Aa 5 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  push_cast
  ring

theorem Zt_addition_6 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 6 = ∑ m ∈ Finset.range 7,
      coefK 6 m * Aa 6 m a b c * Aa 6 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  push_cast
  ring

theorem Zt_addition_7 (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' 7 = ∑ m ∈ Finset.range 8,
      coefK 7 m * Aa 7 m a b c * Aa 7 m a' b' c' * Rc a b a' b' m := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Zt, Rc, Aa, coefK]
  push_cast
  ring

/-- **The addition theorem for `k ≤ 7`.** -/
theorem Zt_addition {k : ℕ} (hk : k ≤ 7) (a b c a' b' c' : ℝ) :
    Zt a b c a' b' c' k = ∑ m ∈ Finset.range (k + 1),
      coefK k m * Aa k m a b c * Aa k m a' b' c' * Rc a b a' b' m := by
  interval_cases k
  · exact Zt_addition_0 a b c a' b' c'
  · exact Zt_addition_1 a b c a' b' c'
  · exact Zt_addition_2 a b c a' b' c'
  · exact Zt_addition_3 a b c a' b' c'
  · exact Zt_addition_4 a b c a' b' c'
  · exact Zt_addition_5 a b c a' b' c'
  · exact Zt_addition_6 a b c a' b' c'
  · exact Zt_addition_7 a b c a' b' c'

end Kissing4

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/


/-! Positivity of the degree-at-most-seven three-point kernels on the unit sphere in `ℝ⁴`.

The orthogonal projection and moment proofs below are independent implementations.
The scalar solid-kernel additions are from the attributed Apache-licensed modules.
-/

namespace Kissing4Clean

open Finset Submodule
open scoped RealInnerProductSpace BigOperators

abbrev R4 := EuclideanSpace ℝ (Fin 4)

noncomputable def kernel (k : ℕ) (u v t : ℝ) : ℝ :=
  Kissing8.Zg 3 k (t - u * v) (1 - u ^ 2) (1 - v ^ 2)

noncomputable def symmetricAverage (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) : ℝ :=
  (f u v t + f u t v + f v u t + f v t u + f t u v + f t v u) / 6

theorem symmetricAverage_swap12 (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) :
    symmetricAverage f u v t = symmetricAverage f v u t := by
  unfold symmetricAverage
  ring

theorem symmetricAverage_swap23 (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) :
    symmetricAverage f u v t = symmetricAverage f u t v := by
  unfold symmetricAverage
  ring

private theorem rc_as_solid (a b c d : ℝ) (k : ℕ) :
    Kissing4.Rc a b c d k = Kissing8.Zc k (a*c+b*d) (a^2+b^2) (c^2+d^2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [Kissing4.Rc, Kissing8.Zc, ih (k + 1) (by omega), ih k (by omega)]

private theorem zt_as_solid (a b c d e f : ℝ) (k : ℕ) :
    Kissing4.Zt a b c d e f k =
      Kissing8.Zg 3 k (a*d+b*e+c*f) (a^2+b^2+c^2) (d^2+e^2+f^2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => norm_num [Kissing4.Zt, Kissing8.Zg]
    | k + 2 =>
      rw [Kissing4.Zt, Kissing8.Zg, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

private theorem sum_move {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq τ] (s : Finset τ) (f : ι → κ → τ → ℝ) :
    (∑ i, ∑ j, ∑ a ∈ s, f i j a) = ∑ a ∈ s, ∑ i, ∑ j, f i j a := by
  calc
    (∑ i, ∑ j, ∑ a ∈ s, f i j a) = ∑ i, ∑ a ∈ s, ∑ j, f i j a :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem solid_legendre_nonneg (k : ℕ) (hk : k ≤ 7) : Kissing8.PSD 3 (Kissing8.Zg 3 k) := by
  intro n x c
  let A (m : ℕ) (i : Fin n) := Kissing4.Aa k m (x i 0) (x i 1) (x i 2)
  let C (m : ℕ) (i : Fin n) := c i * A m i
  let R (m : ℕ) (i j : Fin n) := Kissing4.Rc (x i 0) (x i 1) (x j 0) (x j 1) m
  have hR (m : ℕ) : 0 ≤ ∑ i, ∑ j, C m i * C m j * R m i j := by
    have h := Kissing8.psd_Zc m n (fun i a => x i (Fin.castLE (by decide) a)) (C m)
    simpa [R, rc_as_solid, Kissing8.dot, Fin.sum_univ_two, pow_two] using h
  have hZ (i j : Fin n) :
      Kissing8.Zg 3 k (Kissing8.dot (x i) (x j)) (Kissing8.dot (x i) (x i))
          (Kissing8.dot (x j) (x j)) =
        ∑ m ∈ range (k + 1), Kissing4.coefK k m * A m i * A m j * R m i j := by
    have h := (zt_as_solid (x i 0) (x i 1) (x i 2) (x j 0) (x j 1) (x j 2) k).symm.trans
      (Kissing4.Zt_addition hk (x i 0) (x i 1) (x i 2) (x j 0) (x j 1) (x j 2))
    simpa [Kissing8.dot, Fin.sum_univ_three, A, R, pow_two, add_assoc] using h
  simp_rw [hZ, mul_sum]
  rw [sum_move]
  apply sum_nonneg
  intro m hm
  have eq : (∑ i, ∑ j, c i * c j * (Kissing4.coefK k m * A m i * A m j * R m i j)) =
      Kissing4.coefK k m * ∑ i, ∑ j, C m i * C m j * R m i j := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [C]
    ring
  rw [eq]
  exact mul_nonneg (Kissing4.coefK_nonneg k m) (hR m)

private noncomputable def tangent (e : R4) (he : ‖e‖ = 1) (x : R4) : (ℝ ∙ e)ᗮ :=
  ⟨x - ⟪e, x⟫ • e, by
    rw [mem_orthogonal_singleton_iff_inner_right]
    simp [inner_sub_right, real_inner_smul_right, he]⟩

private theorem tangent_inner (e : R4) (he : ‖e‖ = 1) (x y : R4) :
    ⟪tangent e he x, tangent e he y⟫ = ⟪x, y⟫ - ⟪e, x⟫ * ⟪e, y⟫ := by
  change ⟪x - ⟪e, x⟫ • e, y - ⟪e, y⟫ • e⟫ = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  rw [real_inner_comm x e]
  ring

theorem projectedMoment_nonneg {n : ℕ} (k : ℕ) (hk : k ≤ 7)
    (e : R4) (he : ‖e‖ = 1) (x : Fin n → R4) (hx : ∀ i, ‖x i‖ = 1)
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * kernel k ⟪e, x i⟫ ⟪e, x j⟫ ⟪x i, x j⟫ := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  let _ : Fact (Module.finrank ℝ R4 = 3 + 1) := ⟨by simp [R4]⟩
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 he0
  let y (i : Fin n) := B.repr (tangent e he (x i))
  have hinner (i j : Fin n) :
      Kissing8.dot (fun a => y i a) (fun a => y j a) = ⟪x i, x j⟫ - ⟪e, x i⟫ * ⟪e, x j⟫ := by
    have hdot : Kissing8.dot (fun a => y i a) (fun a => y j a) = ⟪y i, y j⟫ := by
      simp [Kissing8.dot, PiLp.inner_apply, mul_comm]
    rw [hdot]
    dsimp [y]
    rw [LinearIsometryEquiv.inner_map_map, tangent_inner]
  have hnorm (i : Fin n) : ⟪x i, x i⟫ = 1 := by simp [hx i]
  have h := solid_legendre_nonneg k hk n (fun i a => y i a) c
  simpa [kernel, hinner, hnorm, hx, pow_two] using h

/-- The unsymmetrized scalar polynomial for a matrix block. -/
noncomputable def rawBlock {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : ℕ)
    (u v t : ℝ) : ℝ :=
  ∑ a, ∑ b, F a b * (u ^ (a : ℕ) * v ^ (b : ℕ) * kernel k u v t)

private theorem rawBlock_outer {m : ℕ} (w : Fin m → ℝ) (k : ℕ) (u v t : ℝ) :
    rawBlock (Matrix.vecMulVec w (star w)) k u v t =
      (∑ a, w a * u ^ (a : ℕ)) * (∑ b, w b * v ^ (b : ℕ)) * kernel k u v t := by
  unfold rawBlock
  simp only [Matrix.vecMulVec_apply, star_trivial]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

private theorem rawBlock_sum {m r : ℕ} (F : Fin r → Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (u v t : ℝ) :
    rawBlock (∑ i, F i) k u v t = ∑ i, rawBlock (F i) k u v t := by
  simp only [rawBlock, Matrix.sum_apply, sum_mul]
  rw [sum_move univ]

private noncomputable def moment {n : ℕ} (t : Fin n → Fin n → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, f (t i j) (t i l) (t j l)

private theorem moment_swap12 {n : ℕ} (t : Fin n → Fin n → ℝ)
    (ht : ∀ i j, t i j = t j i) (f : ℝ → ℝ → ℝ → ℝ) :
    moment t (fun a b c => f b a c) = moment t f := by
  unfold moment
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [ht k j]

private theorem moment_swap23 {n : ℕ} (t : Fin n → Fin n → ℝ)
    (ht : ∀ i j, t i j = t j i) (f : ℝ → ℝ → ℝ → ℝ) :
    moment t (fun a b c => f a c b) = moment t f := by
  unfold moment
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [ht j i]

private theorem moment_average {n : ℕ} (t : Fin n → Fin n → ℝ)
    (ht : ∀ i j, t i j = t j i) (f : ℝ → ℝ → ℝ → ℝ) :
    moment t (symmetricAverage f) = moment t f := by
  have h1 := moment_swap12 t ht f
  have h2 := moment_swap23 t ht f
  have h3 : moment t (fun a b c => f b c a) = moment t f :=
    (moment_swap12 t ht (fun a b c => f a c b)).trans h2
  have h4 : moment t (fun a b c => f c a b) = moment t f :=
    (moment_swap23 t ht (fun a b c => f b a c)).trans h1
  have h5 : moment t (fun a b c => f c b a) = moment t f :=
    (moment_swap12 t ht (fun a b c => f c a b)).trans h4
  have heq : moment t (symmetricAverage f) =
      (moment t f + moment t (fun a b c => f a c b) + moment t (fun a b c => f b a c) +
        moment t (fun a b c => f b c a) + moment t (fun a b c => f c a b) +
          moment t (fun a b c => f c b a)) / 6 := by
    simp only [moment, symmetricAverage, ← sum_div, sum_add_distrib]
  rw [heq, h1, h2, h3, h4, h5]
  ring

theorem blockMoment_nonneg {n m : ℕ} (k : ℕ) (hk : k ≤ 7)
    (x : Fin n → R4) (hx : ∀ i, ‖x i‖ = 1)
    (F : Matrix (Fin m) (Fin m) ℝ) (hF : F.PosSemidef) :
    0 ≤ ∑ i, ∑ j, ∑ l, symmetricAverage (rawBlock F k)
      ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫ := by
  let t (i j : Fin n) := ⟪x i, x j⟫
  change 0 ≤ moment t (symmetricAverage (rawBlock F k))
  rw [moment_average t (fun i j => real_inner_comm _ _) _]
  obtain ⟨r, w, e⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hF
  subst F
  unfold moment
  simp_rw [rawBlock_sum, rawBlock_outer]
  refine sum_nonneg fun i _ => ?_
  rw [sum_move univ]
  refine sum_nonneg fun a _ => ?_
  exact projectedMoment_nonneg k hk (x i) (hx i) x hx
    (fun j => ∑ b, w a b * t i j ^ (b : ℕ))

/-- A three-point Gram determinant is nonnegative. -/
theorem inner_gram3_nonneg (x y z : R4) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ - ⟪x, y⟫ ^ 2 - ⟪x, z⟫ ^ 2 - ⟪y, z⟫ ^ 2 := by
  let v : Fin 3 → R4 := ![x, y, z]
  have h := (Matrix.posSemidef_gram ℝ v).det_nonneg
  rw [Matrix.det_fin_three] at h
  have hxx : ⟪x, x⟫ = 1 := by simp [hx]
  have hyy : ⟪y, y⟫ = 1 := by simp [hy]
  have hzz : ⟪z, z⟫ = 1 := by simp [hz]
  have hv0 : v 0 = x := rfl
  have hv1 : v 1 = y := rfl
  have hv2 : v 2 = z := rfl
  simp only [Matrix.gram, Matrix.of_apply, hv0, hv1, hv2, hxx, hyy, hzz] at h
  simp only [real_inner_comm x y, real_inner_comm x z, real_inner_comm y z] at h
  nlinarith only [h]


end Kissing4Clean


/-! Counting ordered triples for the three-point bound at 25 points.

The proof partitions the triples by their equality pattern and counts the
possible third entries for each ordered pair of distinct entries.
-/

namespace Kissing4Clean

open Finset
open scoped BigOperators

def ThreeDistinct {ι : Type*} (i j k : ι) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

instance {ι : Type*} [DecidableEq ι] (i j k : ι) : Decidable (ThreeDistinct i j k) :=
  inferInstanceAs (Decidable (i ≠ j ∧ i ≠ k ∧ j ≠ k))

noncomputable def tripleDistinctSum (f : Fin 25 → Fin 25 → Fin 25 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if ThreeDistinct i j k then f i j k else 0

noncomputable def pairDistinctSum (f : Fin 25 → Fin 25 → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then f i j else 0

noncomputable def reduced25 (s : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) : ℝ :=
  23 * s u v t + (s u u 1 + s v v 1 + s t t 1) + s 1 1 1 / 24

private theorem tripleDistinctSum_swap12 (f : Fin 25 → Fin 25 → Fin 25 → ℝ) :
    tripleDistinctSum (fun i j k => f j i k) = tripleDistinctSum f := by
  unfold tripleDistinctSum
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1
  apply propext
  constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h.symm, h'', h'⟩

private theorem tripleDistinctSum_swap23 (f : Fin 25 → Fin 25 → Fin 25 → ℝ) :
    tripleDistinctSum (fun i j k => f i k j) = tripleDistinctSum f := by
  unfold tripleDistinctSum
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1
  apply propext
  constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h', h, Ne.symm h''⟩

private theorem tripleDistinctSum_add (f g : Fin 25 → Fin 25 → Fin 25 → ℝ) :
    tripleDistinctSum (fun i j k => f i j k + g i j k) =
      tripleDistinctSum f + tripleDistinctSum g := by
  unfold tripleDistinctSum
  simp_rw [ite_add_zero, sum_add_distrib]

private theorem tripleDistinctSum_scale (a : ℝ) (f : Fin 25 → Fin 25 → Fin 25 → ℝ) :
    tripleDistinctSum (fun i j k => a * f i j k) = a * tripleDistinctSum f := by
  unfold tripleDistinctSum
  simp_rw [mul_sum, mul_ite, mul_zero]

private theorem tripleDistinctSum_pair (g : Fin 25 → Fin 25 → ℝ) :
    tripleDistinctSum (fun i j _ => g i j) = 23 * pairDistinctSum g := by
  unfold tripleDistinctSum pairDistinctSum
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [ThreeDistinct, h]
  · have hmem : j ∈ (univ : Finset (Fin 25)).erase i := by simp [Ne.symm h]
    have hcard : ((univ : Finset (Fin 25)).erase i |>.erase j).card = 23 := by
      rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ i)]
      simp
    have hsum : (∑ k : Fin 25, if ThreeDistinct i j k then g i j else 0) =
        ∑ _k ∈ ((univ : Finset (Fin 25)).erase i |>.erase j), g i j := by
      let rest := ((univ : Finset (Fin 25)).erase i).erase j
      have hs : ∑ k ∈ rest, (if ThreeDistinct i j k then g i j else 0) =
          ∑ k : Fin 25, (if ThreeDistinct i j k then g i j else 0) := by
        refine sum_subset (subset_univ rest) fun k _ hn => if_neg ?_
        rintro ⟨_, hik, hjk⟩
        exact hn (mem_erase.mpr ⟨hjk.symm, mem_erase.mpr ⟨hik.symm, mem_univ k⟩⟩)
      rw [← hs]
      refine sum_congr rfl fun k hkr => if_pos ?_
      have hk := mem_erase.mp hkr
      exact ⟨h, (ne_of_mem_erase hk.2).symm, hk.1.symm⟩
    rw [hsum, sum_const, hcard]
    simp [h, nsmul_eq_mul]

private theorem tripleDistinctSum_const (c : ℝ) :
    tripleDistinctSum (fun _ _ _ => c) = 23 * (25 * 24) * c := by
  rw [tripleDistinctSum_pair]
  unfold pairDistinctSum
  have h (i : Fin 25) : (∑ j : Fin 25, if i ≠ j then c else 0) = 24 * c := by
    rw [← sum_filter]
    have he : (univ : Finset (Fin 25)).filter (fun j => i ≠ j) = univ.erase i := by
      ext j
      simp [ne_comm]
    rw [he, sum_const, card_erase_of_mem (mem_univ i)]
    norm_num [nsmul_eq_mul]
  simp_rw [h]
  norm_num [nsmul_eq_mul]
  ring

private theorem orderedTripleSplit (t : Fin 25 → Fin 25 → ℝ)
    (ht : ∀ i j, t i j = t j i) (hdiag : ∀ i, t i i = 1)
    (s : ℝ → ℝ → ℝ → ℝ)
    (hs12 : ∀ u v w, s u v w = s v u w) (hs23 : ∀ u v w, s u v w = s u w v) :
    (∑ i, ∑ j, ∑ k, s (t i j) (t i k) (t j k)) =
      tripleDistinctSum (fun i j k => s (t i j) (t i k) (t j k)) +
        3 * pairDistinctSum (fun i j => s (t i j) (t i j) 1) + 25 * s 1 1 1 := by
  let f (i j k : Fin 25) := s (t i j) (t i k) (t j k)
  let g (i j : Fin 25) := s (t i j) (t i j) 1
  let c := s 1 1 1
  have diag1 (i j : Fin 25) : f i i j = g i j := by
    simp only [f, g, hdiag]
    rw [hs12 1, hs23 _ 1]
  have diag2 (i j : Fin 25) : f i j i = g i j := by
    simp only [f, g, hdiag]
    rw [ht j i, hs23 _ 1]
  have diag3 (i j : Fin 25) : f i j j = g i j := by simp [f, g, hdiag]
  have diag0 (i : Fin 25) : f i i i = c := by simp [f, c, hdiag]
  have pointwise (i j k : Fin 25) : f i j k =
      (if ThreeDistinct i j k then f i j k else 0) +
      (if i = j ∧ j = k then c else 0) +
      (if i = j ∧ i ≠ k then g i k else 0) +
      (if i = k ∧ i ≠ j then g i j else 0) +
      (if j = k ∧ i ≠ j then g i j else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        simp [ThreeDistinct, diag0]
      · simp [ThreeDistinct, hik, diag1]
    · by_cases hik : i = k
      · subst k
        simp [ThreeDistinct, hij, Ne.symm hij, diag2]
      · by_cases hjk : j = k
        · subst k
          simp [ThreeDistinct, hij, diag3]
        · simp [ThreeDistinct, hij, hik, hjk]
  have eq0 : (∑ i : Fin 25, ∑ j : Fin 25, ∑ k : Fin 25, if i = j ∧ j = k then c else 0) =
      25 * c := by simp [ite_and, sum_ite_irrel, nsmul_eq_mul]
  have eq1 : (∑ i : Fin 25, ∑ j : Fin 25, ∑ k : Fin 25, if i = j ∧ i ≠ k then g i k else 0) =
      pairDistinctSum g := by
    unfold pairDistinctSum
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases hi : i = k <;> simp [hi]
  have eq2 : (∑ i : Fin 25, ∑ j : Fin 25, ∑ k : Fin 25, if i = k ∧ i ≠ j then g i j else 0) =
      pairDistinctSum g := by
    unfold pairDistinctSum
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i = j <;> simp [hi]
  have eq3 : (∑ i : Fin 25, ∑ j : Fin 25, ∑ k : Fin 25, if j = k ∧ i ≠ j then g i j else 0) =
      pairDistinctSum g := by
    unfold pairDistinctSum
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i = j <;> simp [hi]
  change (∑ i, ∑ j, ∑ k, f i j k) = tripleDistinctSum f + 3 * pairDistinctSum g + 25 * c
  have hsum : (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k,
      ((if ThreeDistinct i j k then f i j k else 0) +
      (if i = j ∧ j = k then c else 0) +
      (if i = j ∧ i ≠ k then g i k else 0) +
      (if i = k ∧ i ≠ j then g i j else 0) +
      (if j = k ∧ i ≠ j then g i j else 0)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => pointwise i j k
  rw [hsum]
  simp only [sum_add_distrib]
  rw [eq0, eq1, eq2, eq3]
  change tripleDistinctSum f + 25 * c + pairDistinctSum g + pairDistinctSum g + pairDistinctSum g = _
  ring

theorem reduced25_sum (t : Fin 25 → Fin 25 → ℝ)
    (ht : ∀ i j, t i j = t j i) (hdiag : ∀ i, t i i = 1)
    (s : ℝ → ℝ → ℝ → ℝ)
    (hs12 : ∀ u v w, s u v w = s v u w) (hs23 : ∀ u v w, s u v w = s u w v) :
    tripleDistinctSum (fun i j k => reduced25 s (t i j) (t i k) (t j k)) =
      23 * ∑ i, ∑ j, ∑ k, s (t i j) (t i k) (t j k) := by
  let g (i j : Fin 25) := s (t i j) (t i j) 1
  have h13 : tripleDistinctSum (fun i _ k => g i k) = 23 * pairDistinctSum g := by
    rw [← tripleDistinctSum_pair g]
    exact tripleDistinctSum_swap23 (fun i j _ => g i j)
  have h23 : tripleDistinctSum (fun _ j k => g j k) = 23 * pairDistinctSum g := by
    calc
      _ = tripleDistinctSum (fun i _ k => g i k) := tripleDistinctSum_swap12 _
      _ = _ := h13
  have hconst : tripleDistinctSum (fun _ _ _ => s 1 1 1 / 24) = 23 * (25 * s 1 1 1) := by
    rw [tripleDistinctSum_const]
    ring
  unfold reduced25
  simp only [tripleDistinctSum_add, tripleDistinctSum_scale]
  change 23 * _ + (tripleDistinctSum (fun i j _ => g i j) +
    tripleDistinctSum (fun i _ k => g i k) + tripleDistinctSum (fun _ j k => g j k)) + _ = _
  rw [tripleDistinctSum_pair, h13, h23, hconst, orderedTripleSplit t ht hdiag s hs12 hs23]
  change 23 * _ + (23 * pairDistinctSum g + 23 * pairDistinctSum g + 23 * pairDistinctSum g) + _ =
    23 * (_ + 3 * pairDistinctSum g + 25 * s 1 1 1)
  ring

theorem impossible_reduced25 (t : Fin 25 → Fin 25 → ℝ)
    (ht : ∀ i j, t i j = t j i) (hdiag : ∀ i, t i i = 1)
    (s : ℝ → ℝ → ℝ → ℝ)
    (hs12 : ∀ u v w, s u v w = s v u w) (hs23 : ∀ u v w, s u v w = s u w v)
    (hpos : 0 ≤ ∑ i, ∑ j, ∑ k, s (t i j) (t i k) (t j k))
    (hneg : ∀ i j k : Fin 25, ThreeDistinct i j k → reduced25 s (t i j) (t i k) (t j k) < 0) :
    False := by
  let v (i j k : Fin 25) := if ThreeDistinct i j k then reduced25 s (t i j) (t i k) (t j k) else 0
  have hv (i j k : Fin 25) : v i j k ≤ 0 := by
    unfold v
    split
    · exact (hneg i j k ‹_›).le
    · exact le_rfl
  have hrow (i j : Fin 25) : (∑ k, v i j k) ≤ 0 := sum_nonpos fun k _ => hv i j k
  have hcol (i : Fin 25) : (∑ j, ∑ k, v i j k) ≤ 0 := sum_nonpos fun j _ => hrow i j
  have hstrict : v 0 1 2 < 0 := by
    have hd : ThreeDistinct (0 : Fin 25) 1 2 := by decide
    simpa [v, hd] using hneg 0 1 2 hd
  have hs0 : (∑ k, v 0 1 k) < 0 := by
    simpa only [sum_const_zero] using sum_lt_sum (g := fun _ => (0 : ℝ))
      (fun k _ => hv 0 1 k) ⟨2, mem_univ 2, hstrict⟩
  have hs1 : (∑ j, ∑ k, v 0 j k) < 0 := by
    simpa only [sum_const_zero] using sum_lt_sum (g := fun _ => (0 : ℝ))
      (fun j _ => hrow 0 j) ⟨1, mem_univ 1, hs0⟩
  have hs2 : (∑ i, ∑ j, ∑ k, v i j k) < 0 := by
    simpa only [sum_const_zero] using sum_lt_sum (g := fun _ => (0 : ℝ))
      (fun i _ => hcol i) ⟨0, mem_univ 0, hs1⟩
  have he := reduced25_sum t ht hdiag s hs12 hs23
  change tripleDistinctSum (fun i j k => reduced25 s (t i j) (t i k) (t j k)) < 0 at hs2
  rw [he] at hs2
  linarith


end Kissing4Clean


/-! The geometric soundness statement for a negative real three-point certificate. -/

namespace Kissing4Clean

open Finset
open scoped RealInnerProductSpace BigOperators

noncomputable def certificateKernel {m : Fin 8 → ℕ}
    (F : (k : Fin 8) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (u v t : ℝ) : ℝ :=
  ∑ k, symmetricAverage (rawBlock (F k) k.val) u v t

theorem certificateKernel_swap12 {m : Fin 8 → ℕ}
    (F : (k : Fin 8) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (u v t : ℝ) :
    certificateKernel F u v t = certificateKernel F v u t := by
  unfold certificateKernel
  exact sum_congr rfl fun k _ => symmetricAverage_swap12 _ _ _ _

theorem certificateKernel_swap23 {m : Fin 8 → ℕ}
    (F : (k : Fin 8) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (u v t : ℝ) :
    certificateKernel F u v t = certificateKernel F u t v := by
  unfold certificateKernel
  exact sum_congr rfl fun k _ => symmetricAverage_swap23 _ _ _ _

theorem certificateMoment_nonneg {n : ℕ} {m : Fin 8 → ℕ}
    (F : (k : Fin 8) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, (F k).PosSemidef)
    (x : Fin n → R4) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, ∑ l, certificateKernel F ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫ := by
  let f (i j l : Fin n) (k : Fin 8) :=
    symmetricAverage (rawBlock (F k) k.val) ⟪x i, x j⟫ ⟪x i, x l⟫ ⟪x j, x l⟫
  have he : (∑ i, ∑ j, ∑ l, ∑ k, f i j l k) = ∑ k, ∑ i, ∑ j, ∑ l, f i j l k := by
    calc
      (∑ i, ∑ j, ∑ l, ∑ k, f i j l k) = ∑ i, ∑ j, ∑ k, ∑ l, f i j l k :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j l k := sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_comm
  change 0 ≤ ∑ i, ∑ j, ∑ l, ∑ k, f i j l k
  rw [he]
  exact sum_nonneg fun k _ => blockMoment_nonneg k.val (by omega) x hx (F k) (hF k)

theorem cardinal_le_24_of_certificate {m : Fin 8 → ℕ}
    (F : (k : Fin 8) → Matrix (Fin (m k)) (Fin (m k)) ℝ) (hF : ∀ k, (F k).PosSemidef)
    (hneg : ∀ u v t : ℝ, -1 ≤ u → u ≤ 1 / 2 → -1 ≤ v → v ≤ 1 / 2 →
      -1 ≤ t → t ≤ 1 / 2 → 0 ≤ 1 + 2*u*v*t - u^2 - v^2 - t^2 →
      reduced25 (certificateKernel F) u v t < 0)
    {n : ℕ} (x : Fin n → R4) (hx : ∀ i, ‖x i‖ = 1)
    (hxy : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1 / 2) : n ≤ 24 := by
  by_contra bad
  have hn : 25 ≤ n := by omega
  let y (i : Fin 25) : R4 := x (Fin.castLE hn i)
  have hy (i : Fin 25) : ‖y i‖ = 1 := hx _
  let t (i j : Fin 25) : ℝ := ⟪y i, y j⟫
  have tsymm (i j : Fin 25) : t i j = t j i := real_inner_comm _ _
  have tdiag (i : Fin 25) : t i i = 1 := by simp [t, hy i]
  have tlow (i j : Fin 25) : -1 ≤ t i j := by
    have h := abs_real_inner_le_norm (y i) (y j)
    rw [hy i, hy j, one_mul] at h
    exact (abs_le.mp h).1
  have tupper (i j : Fin 25) (hij : i ≠ j) : t i j ≤ 1 / 2 :=
    hxy _ _ fun he => hij (Fin.castLE_injective hn he)
  refine impossible_reduced25 t tsymm tdiag _ (certificateKernel_swap12 F)
    (certificateKernel_swap23 F) (certificateMoment_nonneg F hF y hy) ?_
  intro i j k hijk
  exact hneg _ _ _ (tlow i j) (tupper i j hijk.1) (tlow i k) (tupper i k hijk.2.1)
    (tlow j k) (tupper j k hijk.2.2) (inner_gram3_nonneg _ _ _ (hy i) (hy j) (hy k))


end Kissing4Clean

set_option autoImplicit false

namespace Kissing4Arithmetic

open Finset
open scoped Matrix

def leftFactors : Array (Array (Array ℚ)) :=
#[
#[
#[
1,
0,
0,
0,
0,
0,
0,
0
],
#[
(-29570 / 196003),
1,
0,
0,
0,
0,
0,
0
],
#[
(408504 / 196003),
(-124511303363 / 103265733057),
1,
0,
0,
0,
0,
0
],
#[
(-177099 / 196003),
(-93189243620 / 103265733057),
(-71689072493996 / 484808082228163),
1,
0,
0,
0,
0
],
#[
(-1599187 / 196003),
(41782586251 / 34421911019),
(-2659978666927599 / 969616164456326),
(3562387370349282505 / 2068572946166377938),
1,
0,
0,
0
],
#[
(1012822 / 196003),
(-60680867394 / 34421911019),
(914872692102705 / 484808082228163),
(-1371730238971809385 / 2068572946166377938),
(-21401090476231177871753 / 39311368349329940035490),
1,
0,
0
],
#[
(-1227101 / 196003),
(198763381060 / 103265733057),
(-1092991302527498 / 484808082228163),
(131919720151965025 / 147755210440455567),
(13121562623159300779007 / 19655684174664970017745),
(-91236797998284749014728662 / 204945296196990518187323849),
1,
0
],
#[
(1089523 / 196003),
(-183450981883 / 103265733057),
(1950988262720485 / 969616164456326),
(-112710543136181900 / 147755210440455567),
(-23245542948457489004177 / 39311368349329940035490),
(82427200325041871557227631 / 204945296196990518187323849),
(-48038047531463448511512977987 / 159817287993666004122373289724),
1
]
],
#[
#[
1,
0,
0,
0,
0,
0,
0
],
#[
(1862245 / 375744),
1,
0,
0,
0,
0,
0
],
#[
(673159 / 375744),
(-2941485391555 / 2561281382183),
1,
0,
0,
0,
0
],
#[
(-721769 / 125248),
(-2972103774969 / 2561281382183),
(-16315597260431511129 / 14384143734545043712),
1,
0,
0,
0
],
#[
(-3203 / 23484),
(2922990716720 / 2561281382183),
(10541987929242997913 / 7192071867272521856),
(-3449158412943242827089458 / 1837121951926677654138585),
1,
0,
0
],
#[
(633907 / 375744),
(-1693620425887 / 2561281382183),
(-5082889899082559155 / 3596035933636260928),
(3184549683337697204005324 / 1837121951926677654138585),
(-22444011702435706929387881839 / 25457277031267094168266667408),
1,
0
],
#[
(-520981 / 93936),
(559197834916 / 2561281382183),
(13899758609759101835 / 14384143734545043712),
(-2791477955304613053231883 / 1837121951926677654138585),
(12099660189751499196157092359 / 12728638515633547084133333704),
(-44688726371535468027997189830830 / 78908691670002721634722988031047),
1
]
],
#[
#[
1,
0,
0,
0,
0,
0
],
#[
(-1303783 / 2411561),
1,
0,
0,
0,
0
],
#[
(-78759 / 2411561),
(-1173335736223 / 39710123773),
1,
0,
0,
0
],
#[
(-5030142 / 2411561),
(-782833711994 / 39710123773),
(56272897822063931 / 80983745747648572),
1,
0,
0
],
#[
(-3256019 / 2411561),
(-409424225083 / 39710123773),
(29778010233348061 / 80983745747648572),
(297659929252601978333 / 601084452165270513315),
1,
0
],
#[
(5925059 / 2411561),
(-490784751872 / 39710123773),
(15578227843916301 / 40491872873824286),
(-155633906736230073238 / 200361484055090171105),
(-492378468139509336331344 / 1262738554419039441251723),
1
]
],
#[
#[
1,
0,
0,
0,
0
],
#[
(2840233 / 1679171),
1,
0,
0,
0
],
#[
(436515 / 1679171),
(-1582147322261 / 3213540421942),
1,
0,
0
],
#[
(-3222612 / 1679171),
(-1657997000273 / 3213540421942),
(-4404560820407061 / 12057600641273771),
1,
0
],
#[
(-28341 / 1679171),
(4747738772143 / 11247391476797),
(-4978328844125500 / 12057600641273771),
(76312397603455191 / 841346061218248775),
1
]
],
#[
#[
1,
0,
0,
0
],
#[
(-55727 / 1945726),
1,
0,
0
],
#[
(345870 / 972863),
(24358415262 / 861100378727),
1,
0
],
#[
(-2821839 / 1945726),
(1360437006759 / 861100378727),
(-601715007585631 / 1492345341008757),
1
]
],
#[
#[
1,
0,
0
],
#[
(753307 / 286057),
1,
0
],
#[
(-1150394 / 286057),
(-4677134554 / 3501768435),
1
]
],
#[
#[
1,
0
],
#[
0,
1
]
],
#[
#[
1
]
]
]

def diagonals : Array (Array ℚ) :=
#[
#[
(196003 / 268435456),
(103265733057 / 52614154682368),
(484808082228163 / 13860092071165034496),
(1034286473083188969 / 65069839312701215473664),
(19655684174664970017745 / 277639161036717556827684864),
(204945296196990518187323849 / 21105130177672699495758828666880),
(119862965995249503091779967293 / 13753646009923553894322642706497536),
(106915196092099359750181589193359 / 14300208859754352976095717943094018048)
],
#[
(5871 / 4194304),
(2561281382183 / 100863011979264),
(56188061463066577 / 2685698186603921408),
(1837121951926677654138585 / 3861214182552141761370652672),
(1591079814454193385516666713 / 30821791805815487165856334479360),
(78908691670002721634722988031047 / 6833635768406508680853603595266818048),
(231608346468821283613322647809192661 / 21181890630800582103257930725796643602432)
],
#[
(2411561 / 536870912),
(39710123773 / 1294696953413632),
(20245936436912143 / 5329802591410847744),
(601084452165270513315 / 43477817436716210705137664),
(1262738554419039441251723 / 322704758022989155210132193280),
(5613319251287711689972313419 / 677927599328511334988782948581376)
],
#[
(1679171 / 1610612736),
(11247391476797 / 1352247099260928),
(12057600641273771 / 5175769131230599053312),
(12620190918273731625 / 6473375052812434278449152),
(334626108151032439361 / 271016536316309430526279680)
],
#[
(972863 / 3221225472),
(861100378727 / 12535244305465344),
(497448447002919 / 1849198982602839556096),
(6101660174054260877 / 4807180825477934223458304)
],
#[
(286057 / 32212254720),
(233451229 / 614302729895936),
(8177935229251 / 56399928399337881600)
],
#[
(1 / 125829120),
(1 / 125829120)
],
#[
(1 / 880803840)
]
]

def factorDiagonal (k : Fin 8) (i : Fin (Width k)) : ℚ :=
  (diagonals[k.val]?.getD #[])[i.val]?.getD 0

private theorem factor_nonneg : ∀ (k : Fin 8) (i : Fin (Width k)), 0 ≤ factorDiagonal k i := by
  decide +kernel

private theorem factor_identity :
    ∀ (k : Fin 8) (i j : Fin (Width k)),
    fromBlock blocks k i j =
      ∑ h, fromBlock leftFactors k i h * factorDiagonal k h * fromBlock leftFactors k j h := by
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem coefficientMatrix_psd (k : Fin 8) : (coefficientMatrix k).PosSemidef := by
  let L : Matrix (Fin (Width k)) (Fin (Width k)) ℝ :=
    fun i j => (fromBlock leftFactors k i j : ℝ)
  let d : Fin (Width k) → ℝ := fun i => (factorDiagonal k i : ℝ)
  have hd : 0 ≤ d := fun i => by
    change (0 : ℝ) ≤ (factorDiagonal k i : ℝ)
    exact_mod_cast factor_nonneg k i
  have eq : coefficientMatrix k = L * Matrix.diagonal d * Lᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    calc
      _ = ∑ h, (fromBlock leftFactors k i h : ℝ) * (factorDiagonal k h : ℝ) *
          (fromBlock leftFactors k j h : ℝ) := by
        unfold coefficientMatrix
        exact_mod_cast factor_identity k i j
      _ = _ := by
        refine sum_congr rfl ?_
        intro h _
        rw [Matrix.mul_diagonal d L i h, Matrix.conjTranspose_apply L j h, star_trivial]
  rw [eq]
  exact (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same L

end Kissing4Arithmetic

set_option autoImplicit false

namespace Bernstein

section Ring

variable {R : Type*} [CommRing R]


theorem interpolate_step (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ) :
    interpolate n x (step x a) i = interpolate (n + 1) x a i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]

theorem interpolate_blend (n : ℕ) (x y : R) (a b : ℕ → R) (i : ℕ) :
    interpolate n x (fun j => (1 - y) * a j + y * b j) i =
      (1 - y) * interpolate n x a i + y * interpolate n x b i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]; ring

theorem interpolate_shift (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ) :
    interpolate n x (fun j => a (j + 1)) i = interpolate n x a (i + 1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]

theorem interpolate_congr (n : ℕ) (x : R) (a b : ℕ → R) (i : ℕ)
    (h : ∀ j, i ≤ j → j ≤ i + n → a j = b j) :
    interpolate n x a i = interpolate n x b i := by
  induction n generalizing i with
  | zero => exact h i (le_refl i) (by simp)
  | succ n ih =>
    simp only [interpolate, step]
    rw [ih i (fun j hj hj' => h j hj (by omega)),
      ih (i + 1) (fun j hj hj' => h j (by omega) (by omega))]

/-- The coefficients on the first part of an interval split at `p`. -/
def leftChild (p : R) (a : ℕ → R) (j : ℕ) : R := interpolate j p a 0

/-- The coefficients on the second part of an interval split at `p`. -/
def rightChild (n : ℕ) (p : R) (a : ℕ → R) (j : ℕ) : R := interpolate (n - j) p a j

theorem step_leftChild (x p : R) (a : ℕ → R) :
    step x (leftChild p a) = leftChild p (step (p * x) a) := by
  funext j
  simp only [step, leftChild]
  rw [← interpolate_step j p a 0, ← interpolate_blend]
  congr 1
  funext k
  simp only [step]
  ring

theorem interpolate_leftChild (n : ℕ) (x p : R) (a : ℕ → R) :
    interpolate n x (leftChild p a) 0 = interpolate n (p * x) a 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [← interpolate_step, step_leftChild, ih, interpolate_step]

theorem step_rightChild (n : ℕ) (x p : R) (a : ℕ → R) (j : ℕ) (hj : j ≤ n) :
    step x (rightChild (n + 1) p a) j = rightChild n p (step (p + (1 - p) * x) a) j := by
  have h₁ : n + 1 - j = n - j + 1 := by omega
  have h₂ : n + 1 - (j + 1) = n - j := by omega
  unfold step rightChild
  rw [h₁, h₂, ← interpolate_step, ← interpolate_shift, ← interpolate_blend]
  congr 1
  funext k
  simp only [step]
  ring

theorem interpolate_rightChild (n : ℕ) (x p : R) (a : ℕ → R) :
    interpolate n x (rightChild n p a) 0 = interpolate n (p + (1 - p) * x) a 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [← interpolate_step]
    have h := interpolate_congr n x (step x (rightChild (n + 1) p a))
      (rightChild n p (step (p + (1 - p) * x) a)) 0
      (fun j _ hj => step_rightChild n x p a j (by omega))
    rw [h, ih, interpolate_step]

theorem interpolate_comm (n m : ℕ) (x y : R) (a : ℕ → ℕ → R) (i j : ℕ) :
    interpolate n x (fun k => interpolate m y (a k) j) i =
      interpolate m y (fun l => interpolate n x (fun k => a k l) i) j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [interpolate, step, ih]
    rw [interpolate_blend]


theorem tensorEval_swap12 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w : R) :
    tensorEval n₁ n₂ n₃ a u v w = tensorEval n₂ n₁ n₃ (fun j i k => a i j k) v u w := by
  unfold tensorEval
  exact interpolate_comm n₁ n₂ u v (fun i j => interpolate n₃ w (a i j) 0) 0 0

theorem tensorEval_swap23 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w : R) :
    tensorEval n₁ n₂ n₃ a u v w = tensorEval n₁ n₃ n₂ (fun i k j => a i j k) u w v := by
  unfold tensorEval
  congr 1
  funext i
  exact interpolate_comm n₂ n₃ v w (a i) 0 0

theorem tensorEval_left1 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a r j k) i) u v w =
      tensorEval n₁ n₂ n₃ a (p * u) v w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a r j k) i) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a (p * u) v w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => leftChild p (fun r => a r j k) i) v u w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => a i j k) v (p * u) w]
  unfold tensorEval
  congr 1
  funext j
  congr 1
  funext k
  exact interpolate_leftChild n₁ u p (fun i => a i j k)

theorem tensorEval_right1 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => rightChild n₁ p (fun r => a r j k) i) u v w =
      tensorEval n₁ n₂ n₃ a (p + (1 - p) * u) v w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => rightChild n₁ p (fun r => a r j k) i) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a (p + (1 - p) * u) v w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => rightChild n₁ p (fun r => a r j k) i) v u w,
    tensorEval_swap23 n₂ n₁ n₃ (fun j i k => a i j k) v (p + (1 - p) * u) w]
  unfold tensorEval
  congr 1
  funext j
  congr 1
  funext k
  exact interpolate_rightChild n₁ u p (fun i => a i j k)


theorem tensorEval_left2 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i r k) j) u v w =
      tensorEval n₁ n₂ n₃ a u (p * v) w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i r k) j) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a u (p * v) w]
  exact tensorEval_left1 n₂ n₁ n₃ (fun j i k => a i j k) v u w p

theorem tensorEval_right2 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => rightChild n₂ p (fun r => a i r k) j) u v w =
      tensorEval n₁ n₂ n₃ a u (p + (1 - p) * v) w := by
  rw [tensorEval_swap12 n₁ n₂ n₃ (fun i j k => rightChild n₂ p (fun r => a i r k) j) u v w,
    tensorEval_swap12 n₁ n₂ n₃ a u (p + (1 - p) * v) w]
  exact tensorEval_right1 n₂ n₁ n₃ (fun j i k => a i j k) v u w p

theorem tensorEval_left3 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i j r) k) u v w =
      tensorEval n₁ n₂ n₃ a u v (p * w) := by
  rw [tensorEval_swap23 n₁ n₂ n₃ (fun i j k => leftChild p (fun r => a i j r) k) u v w,
    tensorEval_swap23 n₁ n₂ n₃ a u v (p * w)]
  exact tensorEval_left2 n₁ n₃ n₂ (fun i k j => a i j k) u w v p

theorem tensorEval_right3 (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w p : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => rightChild n₃ p (fun r => a i j r) k) u v w =
      tensorEval n₁ n₂ n₃ a u v (p + (1 - p) * w) := by
  rw [tensorEval_swap23 n₁ n₂ n₃ (fun i j k => rightChild n₃ p (fun r => a i j r) k) u v w,
    tensorEval_swap23 n₁ n₂ n₃ a u v (p + (1 - p) * w)]
  exact tensorEval_right2 n₁ n₃ n₂ (fun i k j => a i j k) u w v p

theorem map_interpolate {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (x : R)
    (a : ℕ → R) (i : ℕ) :
    f (interpolate n x a i) = interpolate n (f x) (fun j => f (a j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, map_add, map_mul, map_sub, map_one, ih]

/-- The ordinary Bernstein basis function with its binomial coefficient. -/
def basis (n k : ℕ) (x : R) : R := (Nat.choose n k : R) * x ^ k * (1 - x) ^ (n - k)

@[simp] theorem basis_zero (n : ℕ) (x : R) : basis n 0 x = (1 - x) ^ n := by simp [basis]

theorem basis_eq_zero_of_lt (n k : ℕ) (x : R) (h : n < k) : basis n k x = 0 := by
  simp [basis, Nat.choose_eq_zero_of_lt h]

theorem basis_succ (n k : ℕ) (x : R) (hk : k ≤ n) :
    basis (n + 1) (k + 1) x = (1 - x) * basis n (k + 1) x + x * basis n k x := by
  rcases hk.lt_or_eq with hk | rfl
  · have h : n - k = n - (k + 1) + 1 := by omega
    simp only [basis, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
    rw [h, pow_succ (1 - x), pow_succ x]
    ring
  · rw [basis_eq_zero_of_lt k (k + 1) x (by omega)]
    simp [basis, pow_succ, mul_comm]

theorem interpolate_eq_sum (n : ℕ) (x : R) (a : ℕ → R) (i : ℕ) :
    interpolate n x a i = ∑ k ∈ Finset.range (n + 1), basis n k x * a (i + k) := by
  induction n generalizing a with
  | zero => simp [interpolate, basis]
  | succ n ih =>
    rw [← interpolate_step, ih]
    have hpad : (∑ k ∈ Finset.range (n + 1), (1 - x) * basis n (k + 1) x * a (i + (k + 1))) =
        ∑ k ∈ Finset.range n, (1 - x) * basis n (k + 1) x * a (i + (k + 1)) := by
      rw [Finset.sum_range_succ, basis_eq_zero_of_lt n (n + 1) x (by omega)]
      simp
    calc
      _ = (∑ k ∈ Finset.range (n + 1), (1 - x) * basis n k x * a (i + k)) +
          (∑ k ∈ Finset.range (n + 1), x * basis n k x * a (i + (k + 1))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [step, ← Nat.add_assoc]
        ring
      _ = (∑ k ∈ Finset.range (n + 1),
            ((1 - x) * basis n (k + 1) x + x * basis n k x) * a (i + (k + 1))) +
          (1 - x) * basis n 0 x * a (i + 0) := by
        rw [Finset.sum_range_succ' (f := fun k => (1 - x) * basis n k x * a (i + k)), ← hpad]
        simp only [add_mul, Finset.sum_add_distrib]
        abel
      _ = _ := by
        rw [Finset.sum_range_succ' (f := fun k => basis (n + 1) k x * a (i + k))]
        congr 1
        · apply Finset.sum_congr rfl
          intro k hk
          have hk' : k ≤ n := by simpa using hk
          rw [basis_succ n k x hk']
        · simp [basis_zero]
          ring

theorem tensorEval_eq_sum (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w : R) :
    tensorEval n₁ n₂ n₃ a u v w =
      ∑ i ∈ Finset.range (n₁ + 1), ∑ j ∈ Finset.range (n₂ + 1), ∑ k ∈ Finset.range (n₃ + 1),
        basis n₁ i u * basis n₂ j v * basis n₃ k w * a i j k := by
  simp only [tensorEval, interpolate_eq_sum, zero_add, Finset.mul_sum, mul_assoc]


theorem interpolate_mul (n : ℕ) (t c : R) (a : ℕ → R) (i : ℕ) :
    interpolate n t (fun j => c * a j) i = c * interpolate n t a i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [interpolate, step, ih]; ring

theorem tensorEval_mul (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → R) (u v w c : R) :
    tensorEval n₁ n₂ n₃ (fun i j k => c * a i j k) u v w =
      c * tensorEval n₁ n₂ n₃ a u v w := by
  simp only [tensorEval, interpolate_mul]

theorem tensorEval_congr (n₁ n₂ n₃ : ℕ) (a b : ℕ → ℕ → ℕ → R) (u v w : R)
    (h : ∀ i j k, i ≤ n₁ → j ≤ n₂ → k ≤ n₃ → a i j k = b i j k) :
    tensorEval n₁ n₂ n₃ a u v w = tensorEval n₁ n₂ n₃ b u v w := by
  apply interpolate_congr
  intro i _ hi
  apply interpolate_congr
  intro j _ hj
  apply interpolate_congr
  intro k _ hk
  exact h i j k (by omega) (by omega) (by omega)

end Ring

section Real

theorem interpolate_nonpos (n : ℕ) (x : ℝ) (a : ℕ → ℝ) (i : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ha : ∀ j, i ≤ j → j ≤ i + n → a j ≤ 0) : interpolate n x a i ≤ 0 := by
  induction n generalizing i with
  | zero => exact ha i (le_refl i) (by simp)
  | succ n ih =>
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₁)
        (ih i (fun j hj hj' => ha j hj (by omega))))
      (mul_nonpos_of_nonneg_of_nonpos hx₀
        (ih (i + 1) (fun j hj hj' => ha j (by omega) (by omega))))

theorem interpolate_neg (n : ℕ) (x : ℝ) (a : ℕ → ℝ) (i : ℕ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ha : ∀ j, i ≤ j → j ≤ i + n → a j < 0) : interpolate n x a i < 0 := by
  induction n generalizing i with
  | zero => exact ha i (le_refl i) (by simp)
  | succ n ih =>
    have h₀ := ih i (fun j hj hj' => ha j hj (by omega))
    have h₁ := ih (i + 1) (fun j hj hj' => ha j (by omega) (by omega))
    change (1 - x) * _ + x * _ < 0
    by_cases h : 0 < x
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₁) h₀.le)
        (mul_neg_of_pos_of_neg h h₁)
    · have h' : x = 0 := le_antisymm (le_of_not_gt h) hx₀
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (sub_pos.mpr (by rw [h']; norm_num)) h₀)
        (mul_nonpos_of_nonneg_of_nonpos hx₀ h₁.le)

theorem tensorEval_nonpos (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (u v w : ℝ)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (ha : ∀ i j k, i ≤ n₁ → j ≤ n₂ → k ≤ n₃ → a i j k ≤ 0) : tensorEval n₁ n₂ n₃ a u v w ≤ 0 := by
  apply interpolate_nonpos _ _ _ _ hu₀ hu₁
  intro i _ hi
  apply interpolate_nonpos _ _ _ _ hv₀ hv₁
  intro j _ hj
  apply interpolate_nonpos _ _ _ _ hw₀ hw₁
  intro k _ hk
  exact ha i j k (by omega) (by omega) (by omega)

theorem tensorEval_neg (n₁ n₂ n₃ : ℕ) (a : ℕ → ℕ → ℕ → ℝ) (u v w : ℝ)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (ha : ∀ i j k, i ≤ n₁ → j ≤ n₂ → k ≤ n₃ → a i j k < 0) : tensorEval n₁ n₂ n₃ a u v w < 0 := by
  apply interpolate_neg _ _ _ _ hu₀ hu₁
  intro i _ hi
  apply interpolate_neg _ _ _ _ hv₀ hv₁
  intro j _ hj
  apply interpolate_neg _ _ _ _ hw₀ hw₁
  intro k _ hk
  exact ha i j k (by omega) (by omega) (by omega)

end Real

section Integer


theorem halfSum_cast (n : ℕ) (a : ℕ → ℤ) (i : ℕ) :
    (halfSum n a i : ℝ) = (2 : ℝ) ^ n * interpolate n (1 / 2) (fun j => (a j : ℝ)) i := by
  rw [interpolate_eq_sum, Finset.mul_sum]
  simp only [halfSum, Int.cast_sum, Int.cast_mul, ← Nat.choose_eq_fast_choose, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k ≤ n := by simpa using hk
  have hfac : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) = 1 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' h, ← mul_pow]
    norm_num
  simp only [basis]
  calc
    (n.choose k : ℝ) * (a (i + k) : ℝ) =
        (n.choose k : ℝ) * (a (i + k) : ℝ) *
          ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k)) := by rw [hfac, mul_one]
    _ = _ := by ring


theorem leftHalf_cast (n : ℕ) (a : ℕ → ℤ) (i : ℕ) (hi : i ≤ n) :
    (leftHalf n a i : ℝ) = (2 : ℝ) ^ n * leftChild (1 / 2) (fun j => (a j : ℝ)) i := by
  simp only [leftHalf, leftChild, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, halfSum_cast]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem rightHalf_cast (n : ℕ) (a : ℕ → ℤ) (i : ℕ) (hi : i ≤ n) :
    (rightHalf n a i : ℝ) = (2 : ℝ) ^ n * rightChild n (1 / 2) (fun j => (a j : ℝ)) i := by
  simp only [rightHalf, rightChild, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, halfSum_cast]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]


@[simp] theorem coefficient_tabulate (n₁ n₂ n₃ : ℕ) (f : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ)
    (hi : i ≤ n₁) (hj : j ≤ n₂) (hk : k ≤ n₃) : coefficient (tabulate n₁ n₂ n₃ f) i j k = f i j k := by
  simp [coefficient, tabulate, hi, hj, hk, getElem?_pos]




private noncomputable def childCoord (right : Bool) (t : ℝ) : ℝ :=
  if right then 1 / 2 + (1 - 1 / 2) * t else (1 / 2) * t

noncomputable def bisectedEval (d : Degrees) (a : IntTensor) (axis : Axis) (right : Bool) (u v w : ℝ) : ℝ :=
  match axis with
  | .x => intEval d a (childCoord right u) v w
  | .y => intEval d a u (childCoord right v) w
  | .z => intEval d a u v (childCoord right w)

theorem intEval_bisectCoefficients (d : Degrees) (a : IntTensor) (axis : Axis) (right : Bool)
    (u v w : ℝ) : intEval d (bisectCoefficients d a axis right) u v w =
      (2 : ℝ) ^ d.atAxis axis * bisectedEval d a axis right u v w := by
  cases axis <;> cases right
  all_goals
    simp only [intEval, bisectedEval, Degrees.atAxis, childCoord, Bool.false_eq_true, ↓reduceIte]
  · rw [← tensorEval_left1, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact leftHalf_cast _ _ _ hi
  · rw [← tensorEval_right1, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact rightHalf_cast _ _ _ hi
  · rw [← tensorEval_left2, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact leftHalf_cast _ _ _ hj
  · rw [← tensorEval_right2, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact rightHalf_cast _ _ _ hj
  · rw [← tensorEval_left3, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact leftHalf_cast _ _ _ hk
  · rw [← tensorEval_right3, ← tensorEval_mul]
    apply tensorEval_congr
    intro i j k hi hj hk
    rw [bisectCoefficients, coefficient_tabulate _ _ _ _ _ _ _ hi hj hk]
    exact rightHalf_cast _ _ _ hk


theorem checkCoefficients_sound (d : Degrees) (a : IntTensor) (p : ℤ → Bool)
    (h : checkCoefficients d a p = true) (i j k : ℕ) (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    p (coefficient a i j k) = true := by
  simp only [checkCoefficients, List.all_eq_true, List.mem_range, Nat.lt_succ_iff] at h
  exact h i hi j hj k hk


end Integer

end Bernstein

namespace Bernstein


def Interval.Proper (b : Interval) : Prop := b.lower < b.upper

def Interval.Contains (b : Interval) (x : ℝ) : Prop := (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ)



theorem Interval.normalized_mem (b : Interval) (hb : b.Proper) (x : ℝ) (hx : b.Contains x) :
    0 ≤ b.normalized x ∧ b.normalized x ≤ 1 := by
  have hwidth : 0 < (b.upper : ℝ) - (b.lower : ℝ) := by
    apply sub_pos.mpr
    exact_mod_cast hb
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hwidth.le,
    (div_le_iff₀ hwidth).mpr (by simpa using sub_le_sub_right hx.2 (b.lower : ℝ))⟩

theorem Interval.half_proper (b : Interval) (hb : b.Proper) (right : Bool) : (b.half right).Proper := by
  cases right <;> simp only [half, Proper, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Proper at hb <;> linarith

theorem Interval.half_contains (b : Interval) (x : ℝ) (hx : b.Contains x) :
    (b.half false).Contains x ∨ (b.half true).Contains x := by
  rcases le_total x (((b.lower + b.upper) / 2 : ℚ) : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

theorem Interval.childCoord_normalized (b : Interval) (hb : b.Proper) (right : Bool) (x : ℝ) :
    childCoord right ((b.half right).normalized x) = b.normalized x := by
  have hb' : (b.lower : ℝ) < (b.upper : ℝ) := by exact_mod_cast hb
  have hne : (b.upper : ℝ) - (b.lower : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hb')
  cases right with
  | false =>
    change (1 / 2 : ℝ) * ((x - (b.lower : ℝ)) /
      ((((b.lower + b.upper) / 2 : ℚ) : ℝ) - (b.lower : ℝ))) =
      (x - (b.lower : ℝ)) / ((b.upper : ℝ) - (b.lower : ℝ))
    push_cast
    rw [show ((b.lower : ℝ) + (b.upper : ℝ)) / 2 - (b.lower : ℝ) =
      ((b.upper : ℝ) - (b.lower : ℝ)) / 2 by ring]
    field_simp [hne]
  | true =>
    change (1 / 2 : ℝ) + (1 - 1 / 2) * ((x - (((b.lower + b.upper) / 2 : ℚ) : ℝ)) /
      ((b.upper : ℝ) - (((b.lower + b.upper) / 2 : ℚ) : ℝ))) =
      (x - (b.lower : ℝ)) / ((b.upper : ℝ) - (b.lower : ℝ))
    push_cast
    rw [show (b.upper : ℝ) - ((b.lower : ℝ) + (b.upper : ℝ)) / 2 =
      ((b.upper : ℝ) - (b.lower : ℝ)) / 2 by ring]
    field_simp [hne]
    ring


def Box.Proper (b : Box) : Prop := b.x.Proper ∧ b.y.Proper ∧ b.z.Proper

def Box.Contains (b : Box) (u v w : ℝ) : Prop := b.x.Contains u ∧ b.y.Contains v ∧ b.z.Contains w


theorem Box.half_proper (b : Box) (hb : b.Proper) (axis : Axis) (right : Bool) :
    (b.half axis right).Proper := by
  rcases hb with ⟨hx, hy, hz⟩
  cases axis with
  | x => exact ⟨b.x.half_proper hx right, hy, hz⟩
  | y => exact ⟨hx, b.y.half_proper hy right, hz⟩
  | z => exact ⟨hx, hy, b.z.half_proper hz right⟩

theorem Box.half_contains (b : Box) (axis : Axis) (u v w : ℝ) (h : b.Contains u v w) :
    (b.half axis false).Contains u v w ∨ (b.half axis true).Contains u v w := by
  rcases h with ⟨hu, hv, hw⟩
  cases axis with
  | x => exact (b.x.half_contains u hu).imp (fun h => ⟨h, hv, hw⟩) (fun h => ⟨h, hv, hw⟩)
  | y => exact (b.y.half_contains v hv).imp (fun h => ⟨hu, h, hw⟩) (fun h => ⟨hu, h, hw⟩)
  | z => exact (b.z.half_contains w hw).imp (fun h => ⟨hu, hv, h⟩) (fun h => ⟨hu, hv, h⟩)


theorem Box.eval_half (b : Box) (hb : b.Proper) (d : Degrees) (a : IntTensor)
    (axis : Axis) (right : Bool) (u v w : ℝ) :
    (b.half axis right).eval d (bisectCoefficients d a axis right) u v w =
      (2 : ℝ) ^ d.atAxis axis * b.eval d a u v w := by
  unfold eval
  rw [intEval_bisectCoefficients]
  cases axis <;> simp only [bisectedEval, half]
  · rw [b.x.childCoord_normalized hb.1 right u]
  · rw [b.y.childCoord_normalized hb.2.1 right v]
  · rw [b.z.childCoord_normalized hb.2.2 right w]

theorem Box.eval_nonpos (b : Box) (hb : b.Proper) (d : Degrees) (a : IntTensor)
    (hCheck : checkCoefficients d a (fun z => decide (z ≤ 0)) = true)
    (u v w : ℝ) (h : b.Contains u v w) : b.eval d a u v w ≤ 0 := by
  obtain ⟨hu₀, hu₁⟩ := b.x.normalized_mem hb.1 u h.1
  obtain ⟨hv₀, hv₁⟩ := b.y.normalized_mem hb.2.1 v h.2.1
  obtain ⟨hw₀, hw₁⟩ := b.z.normalized_mem hb.2.2 w h.2.2
  apply tensorEval_nonpos _ _ _ _ _ _ _ hu₀ hu₁ hv₀ hv₁ hw₀ hw₁
  intro i j k hi hj hk
  exact_mod_cast of_decide_eq_true (checkCoefficients_sound _ _ _ hCheck i j k hi hj hk)

theorem Box.eval_neg (b : Box) (hb : b.Proper) (d : Degrees) (a : IntTensor)
    (hCheck : checkCoefficients d a (fun z => decide (z < 0)) = true)
    (u v w : ℝ) (h : b.Contains u v w) : b.eval d a u v w < 0 := by
  obtain ⟨hu₀, hu₁⟩ := b.x.normalized_mem hb.1 u h.1
  obtain ⟨hv₀, hv₁⟩ := b.y.normalized_mem hb.2.1 v h.2.1
  obtain ⟨hw₀, hw₁⟩ := b.z.normalized_mem hb.2.2 w h.2.2
  apply tensorEval_neg _ _ _ _ _ _ _ hu₀ hu₁ hv₀ hv₁ hw₀ hw₁
  intro i j k hi hj hk
  exact_mod_cast of_decide_eq_true (checkCoefficients_sound _ _ _ hCheck i j k hi hj hk)


theorem checkTree_sound (polyDegree gramDegree : Degrees) (tree : SignTree) (b : Box)
    (poly gram : IntTensor) (hCheck : checkTree polyDegree gramDegree b poly gram tree = true)
    (hb : b.Proper) (u v w : ℝ) (h : b.Contains u v w) (huv : u ≤ v) (hvw : v ≤ w)
    (hGram : 0 ≤ b.eval gramDegree gram u v w) : b.eval polyDegree poly u v w ≤ 0 := by
  induction tree generalizing b poly gram with
  | polynomial => exact b.eval_nonpos hb polyDegree poly hCheck u v w h
  | outsideGram => exact ((b.eval_neg hb gramDegree gram hCheck u v w h).not_ge hGram).elim
  | outsideOrder =>
    have hout : b.y.upper < b.x.lower ∨ b.z.upper < b.y.lower := of_decide_eq_true hCheck
    rcases hout with hout | hout
    · have hout' : (b.y.upper : ℝ) < (b.x.lower : ℝ) := by exact_mod_cast hout
      exact (hout'.not_ge (h.1.1.trans (huv.trans h.2.1.2))).elim
    · have hout' : (b.z.upper : ℝ) < (b.y.lower : ℝ) := by exact_mod_cast hout
      exact (hout'.not_ge (h.2.1.1.trans (hvw.trans h.2.2.2))).elim
  | split axis left right ihLeft ihRight =>
    simp only [checkTree, Bool.and_eq_true] at hCheck
    rcases b.half_contains axis u v w h with hl | hr
    · have hGramLeft : 0 ≤ (b.half axis false).eval gramDegree
          (bisectCoefficients gramDegree gram axis false) u v w := by
        rw [b.eval_half hb]
        positivity
      have hLeft := ihLeft (b.half axis false) (bisectCoefficients polyDegree poly axis false)
        (bisectCoefficients gramDegree gram axis false) hCheck.1 (b.half_proper hb axis false) hl hGramLeft
      rw [b.eval_half hb] at hLeft
      exact nonpos_of_mul_nonpos_right hLeft (by positivity)
    · have hGramRight : 0 ≤ (b.half axis true).eval gramDegree
          (bisectCoefficients gramDegree gram axis true) u v w := by
        rw [b.eval_half hb]
        positivity
      have hRight := ihRight (b.half axis true) (bisectCoefficients polyDegree poly axis true)
        (bisectCoefficients gramDegree gram axis true) hCheck.2 (b.half_proper hb axis true) hr hGramRight
      rw [b.eval_half hb] at hRight
      exact nonpos_of_mul_nonpos_right hRight (by positivity)

end Bernstein

namespace FourDimCert

open Bernstein

theorem rootBox_proper : rootBox.Proper := by
  norm_num [rootBox, Box.Proper, Interval.Proper]

theorem rootGram_eval (u v w : ℝ) :
    rootBox.eval rootGramDegree rootGram u v w =
      32 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) := by
  norm_num [Box.eval, rootBox, Interval.normalized, rootGramDegree, rootGram,
    intEval, tensorEval, interpolate, step, coefficient]
  ring

theorem rootPoly_nonpos (valid : checkTree rootPolyDegree rootGramDegree rootBox rootPoly rootGram certTree = true)
    (u v w : ℝ) (hu : -1 ≤ u) (hw : w ≤ 1 / 2) (huv : u ≤ v) (hvw : v ≤ w)
    (hGram : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) :
    rootBox.eval rootPolyDegree rootPoly u v w ≤ 0 := by
  refine checkTree_sound rootPolyDegree rootGramDegree certTree rootBox rootPoly rootGram valid
    rootBox_proper u v w ?_ huv hvw ?_
  · have hu' : u ≤ 1 / 2 := le_trans huv (le_trans hvw hw)
    have hv' : -1 ≤ v := le_trans hu huv
    have hv'' : v ≤ 1 / 2 := le_trans hvw hw
    have hw' : -1 ≤ w := le_trans hv' hvw
    simpa [rootBox, Box.Contains, Interval.Contains] using
      And.intro (And.intro hu hu') (And.intro (And.intro hv' hv'') (And.intro hw' hw))
  · rw [rootGram_eval]
    positivity

end FourDimCert

set_option autoImplicit false

namespace Kissing4Arithmetic

theorem rootPoly_box (u v t : ℝ) :
    FourDimCert.rootBox.eval FourDimCert.rootPolyDegree FourDimCert.rootPoly u v t =
      962455385274521852313600 * (r u v t + 1/9600) := by
  have h := root_eval_eq_power_basis u v t
  rw [evaluate_reduced] at h
  linarith

theorem negative_sorted
    (valid : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
        FourDimCert.rootBox FourDimCert.rootPoly FourDimCert.rootGram FourDimCert.certTree = true)
    (u v w : ℝ) (hu : -1 ≤ u) (hw : w ≤ 1/2) (huv : u ≤ v) (hvw : v ≤ w)
    (hGram : 0 ≤ 1 + 2*u*v*w - u^2 - v^2 - w^2) : r u v w < 0 := by
  have h := FourDimCert.rootPoly_nonpos valid u v w hu hw huv hvw hGram
  rw [rootPoly_box] at h
  linarith

end Kissing4Arithmetic

/-! Permutation symmetry lets an exact certificate checker use only ordered arguments. -/

namespace Kissing4Clean

theorem reduced25_swap12 (s : ℝ → ℝ → ℝ → ℝ)
    (hs : ∀ u v t, s u v t = s v u t) (u v t : ℝ) :
    reduced25 s u v t = reduced25 s v u t := by
  simp only [reduced25, hs u v t]
  ring

theorem reduced25_swap23 (s : ℝ → ℝ → ℝ → ℝ)
    (hs : ∀ u v t, s u v t = s u t v) (u v t : ℝ) :
    reduced25 s u v t = reduced25 s u t v := by
  simp only [reduced25, hs u v t]
  ring

def gramDeterminant (u v t : ℝ) : ℝ := 1 + 2*u*v*t - u^2 - v^2 - t^2

def GramRegion (u v t : ℝ) : Prop :=
  u ∈ Set.Icc (-1 : ℝ) (1 / 2) ∧ v ∈ Set.Icc (-1 : ℝ) (1 / 2) ∧
    t ∈ Set.Icc (-1 : ℝ) (1 / 2) ∧ 0 ≤ gramDeterminant u v t

theorem GramRegion.swap12 {u v t : ℝ} (h : GramRegion u v t) : GramRegion v u t := by
  refine ⟨h.2.1, h.1, h.2.2.1, ?_⟩
  have he : gramDeterminant v u t = gramDeterminant u v t := by unfold gramDeterminant; ring
  rw [he]
  exact h.2.2.2

theorem GramRegion.swap23 {u v t : ℝ} (h : GramRegion u v t) : GramRegion u t v := by
  refine ⟨h.1, h.2.2.1, h.2.1, ?_⟩
  have he : gramDeterminant u t v = gramDeterminant u v t := by unfold gramDeterminant; ring
  rw [he]
  exact h.2.2.2

theorem negative_of_sorted (r : ℝ → ℝ → ℝ → ℝ)
    (swap12 : ∀ u v t, r u v t = r v u t)
    (swap23 : ∀ u v t, r u v t = r u t v)
    (sorted : ∀ u v t, u ≤ v → v ≤ t → GramRegion u v t → r u v t < 0)
    {u v t : ℝ} (h : GramRegion u v t) : r u v t < 0 := by
  by_cases huv : u ≤ v
  · by_cases hvt : v ≤ t
    · exact sorted u v t huv hvt h
    · by_cases hut : u ≤ t
      · rw [swap23 u v t]
        exact sorted u t v hut (le_of_not_ge hvt) h.swap23
      · rw [swap23 u v t, swap12 u t v]
        exact sorted t u v (le_of_not_ge hut) huv h.swap23.swap12
  · by_cases hut : u ≤ t
    · rw [swap12 u v t]
      exact sorted v u t (le_of_not_ge huv) hut h.swap12
    · by_cases hvt : v ≤ t
      · rw [swap12 u v t, swap23 v u t]
        exact sorted v t u hvt (le_of_not_ge hut) h.swap12.swap23
      · rw [swap12 u v t, swap23 v u t, swap12 v t u]
        exact sorted t v u (le_of_not_ge hvt) (le_of_not_ge huv) h.swap12.swap23.swap12


end Kissing4Clean

/-! The independently expanded polynomial agrees with the geometric certificate. -/

namespace Kissing4Clean

open Kissing4Arithmetic Finset
open scoped BigOperators InnerProductSpace

theorem rawBlock_eq_block (k : Fin 8) (u v t : ℝ) :
    rawBlock (coefficientMatrix k) k.val u v t = block k u v t := by
  simp only [rawBlock, block, kernel, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem certificateKernel_eq_s (u v t : ℝ) :
    certificateKernel coefficientMatrix u v t = Kissing4Arithmetic.s u v t := by
  simp only [certificateKernel, Kissing4Arithmetic.s, symmetricAverage,
    Kissing4Arithmetic.average, rawBlock_eq_block]

theorem reduced25_certificateKernel_eq_r (u v t : ℝ) :
    reduced25 (certificateKernel coefficientMatrix) u v t = Kissing4Arithmetic.r u v t := by
  simp only [reduced25, Kissing4Arithmetic.r, certificateKernel_eq_s]

theorem arithmetic_r_swap12 (u v t : ℝ) :
    Kissing4Arithmetic.r u v t = Kissing4Arithmetic.r v u t := by
  rw [← reduced25_certificateKernel_eq_r, ← reduced25_certificateKernel_eq_r]
  exact reduced25_swap12 _ (certificateKernel_swap12 coefficientMatrix) _ _ _

theorem arithmetic_r_swap23 (u v t : ℝ) :
    Kissing4Arithmetic.r u v t = Kissing4Arithmetic.r u t v := by
  rw [← reduced25_certificateKernel_eq_r, ← reduced25_certificateKernel_eq_r]
  exact reduced25_swap23 _ (certificateKernel_swap23 coefficientMatrix) _ _ _

theorem cardinal_le_24_of_sorted_certificate
    (sorted : ∀ u v t, u ≤ v → v ≤ t → GramRegion u v t → Kissing4Arithmetic.r u v t < 0)
    {n : ℕ} (x : Fin n → R4) (hx : ∀ i, ‖x i‖ = 1)
    (hxy : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1 / 2) : n ≤ 24 := by
  refine cardinal_le_24_of_certificate coefficientMatrix coefficientMatrix_psd ?_ x hx hxy
  intro u v t hu0 hu1 hv0 hv1 ht0 ht1 hdet
  rw [reduced25_certificateKernel_eq_r]
  exact negative_of_sorted _ arithmetic_r_swap12 arithmetic_r_swap23 sorted
    ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨ht0, ht1⟩, hdet⟩


end Kissing4Clean

set_option autoImplicit false

open scoped InnerProductSpace

namespace KissingNumber

/-- Ruling out an indexed family of 25 points bounds the kissing number in dimension four. -/
theorem kissing_number_four_upper_of_no_twentyFive
    (noTwentyFive : ∀ (x : Fin 25 → Ambient 4), (∀ i, ‖x i‖ = 1) →
      (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ (1 : ℝ) / 2) → False) :
    kissingNumber 4 ≤ (24 : ℕ∞) := by
  unfold kissingNumber
  refine iSup_le fun C => ?_
  classical
  have hCard : C.points.card ≤ 24 := by
    by_contra! hLarge
    have hEnough : 25 ≤ C.points.card := by omega
    let e : Fin C.points.card ≃ C.points := C.points.equivFin.symm
    let index : Fin 25 ↪ C.points := (Fin.castLEEmb hEnough).trans e.toEmbedding
    let x : Fin 25 → Ambient 4 := fun i => (index i).val
    have hUnit (i : Fin 25) : ‖x i‖ = 1 := C.unit_norm (x i) (index i).property
    have hSep (i j : Fin 25) (hij : i ≠ j) : ⟪x i, x j⟫_ℝ ≤ (1 : ℝ) / 2 :=
      C.inner_le (x i) (index i).property (x j) (index j).property
        (fun h => hij (index.injective (Subtype.ext h)))
    exact noTwentyFive x hUnit hSep
  exact_mod_cast hCard

end KissingNumber


theorem solution :
    KissingNumber.kissingNumber 4 = (24 : ℕ∞) := by
  refine le_antisymm (KissingNumber.kissing_number_four_upper_of_no_twentyFive ?_)
    LefebvreVariations.kissing_number_four_lower
  intro x hx hxy
  have upper := Kissing4Clean.cardinal_le_24_of_sorted_certificate (fun u v t huv hvt hGram =>
    Kissing4Arithmetic.negative_sorted FourDimCert.certificate_valid u v t
      hGram.1.1 hGram.2.2.1.2 huv hvt hGram.2.2.2) x hx hxy
  omega

#print axioms solution
