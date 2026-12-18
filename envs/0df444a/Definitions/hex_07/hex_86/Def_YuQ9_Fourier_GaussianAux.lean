-- Prove2me | Definitions.hex_07.hex_86.Def_YuQ9_Fourier_GaussianAux
-- name    : YuQ9_Fourier_GaussianAux
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:44:18.414099+00:00
-- url     : https://prove2.me/theorems/07864983-1239-57bd-948b-1daa062ccc2a
-- title:
--   YuQ9.Fourier.GaussianAux: verbatim lift of upstream YuQ9/Fourier/GaussianAux.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Fourier/GaussianAux.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 67 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 898-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Fourier.GaussianAux`: Shared Gaussian–Fourier Integral Core

Self-contained Gaussian and Fourier integral infrastructure for Section 4 of
`refs/yu_q9_end_to_end_proof.tex`, shared across `YuQ9.Fourier.{Khintchine,Engines,Cos2Pi,S4Lagrange}`:

1. Standard normal density `stdNormalPdf` (`φ`), Khintchine constant `a0 = √(2/π)`,
   `gaussExpect`, and `symPosPartGauss`, reusing `YuHalf.Cert.{erfIntReal, erfReal, erfcReal,
   PhiReal, PhiNegReal}` directly so `Ball96ExtSound` connects definitionally.
2. **Master Fourier Representation (`symPosPartGauss_fourier`, `E_symPosPartGauss_sub_gauss`)**
   for `symPosPartGauss m τ w = E_Z[(w - (m + τ Z))_+ + (-w - (m + τ Z))_+]`, unifying:
   - Theorem 4.1 (`m = 0, τ = s`: `E|W + s Z| - a0 σ`),
   - Refinement 3 `NEW_c` (averaging `m ∈ [a, b]` with `τ = s`), and
   - Theorem 4.3 Mode 4 (2-point average `m = μ ± Δ` with `τ`).
3. **Closed-form Gaussian tail `I_exp(T, α)`** (in terms of `exp` and `erfcReal`) and exact
   antiderivative `M1_antideriv(α, t)` + even Gaussian moments `∫_{t>0} t^{2k} e^{-α t²/2} dt`
   (`k = 1, 2, 3`).
-/

namespace YuQ9.Fourier

open MeasureTheory Set Filter Finset QStab QStab.HC YuHalf.Cert
open scoped Topology

/-! ## 1. Standard Normal Density, Constants, and Basic Properties -/

/-- Standard normal probability density `φ(x) = exp(-x²/2) / √(2 π)`. -/
noncomputable def stdNormalPdf (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Khintchine Gaussian constant `a₀ = √(2 / π) = E|Z|`. -/
noncomputable def a0 : ℝ := Real.sqrt (2 / Real.pi)

/-- Standard normal expectation `E_Z[f(Z)] = ∫ z, f(z) φ(z) dz`. -/
noncomputable def gaussExpect (f : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, f z * stdNormalPdf z

/-- Positive part `x₊ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Symmetric Gaussian-smoothed hinge functional
`S(m, τ; w) = E_Z[(w - (m + τ Z))_+ + (-w - (m + τ Z))_+]`. -/
noncomputable def symPosPartGauss (m τ w : ℝ) : ℝ :=
  gaussExpect (fun z => posPart (w - (m + τ * z)) + posPart (-w - (m + τ * z)))

lemma a0_pos : 0 < a0 := Real.sqrt_pos.mpr (by positivity)

lemma a0_eq_two_mul_stdNormalPdf_zero : a0 = 2 * stdNormalPdf 0 := by
  unfold a0 stdNormalPdf
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hs2.ne', hspi.ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x := by
  unfold stdNormalPdf
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

lemma stdNormalPdf_nonneg (x : ℝ) : 0 ≤ stdNormalPdf x := (stdNormalPdf_pos x).le

lemma stdNormalPdf_neg (x : ℝ) : stdNormalPdf (-x) = stdNormalPdf x := by
  unfold stdNormalPdf; ring_nf

@[fun_prop]
lemma continuous_stdNormalPdf : Continuous stdNormalPdf := by
  unfold stdNormalPdf; fun_prop

lemma hasDerivAt_stdNormalPdf (x : ℝ) :
    HasDerivAt stdNormalPdf (-x * stdNormalPdf x) x := by
  unfold stdNormalPdf
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact (hsq.neg.div_const 2).congr_deriv (by ring)
  have h2 := (Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x h1
  exact (h2.div_const (Real.sqrt (2 * Real.pi))).congr_deriv (by ring)

lemma hasDerivAt_erfReal (x : ℝ) :
    HasDerivAt erfReal ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x :=
  (hasDerivAt_erfIntReal x).const_mul (2 / Real.sqrt Real.pi)

lemma hasDerivAt_PhiReal (x : ℝ) : HasDerivAt PhiReal (stdNormalPdf x) x := by
  unfold PhiReal stdNormalPdf
  have h1 : HasDerivAt (fun t : ℝ => -t / Real.sqrt 2) (-(1 / Real.sqrt 2)) x := by
    simpa using ((hasDerivAt_id x).neg.div_const (Real.sqrt 2)).congr_deriv (by ring)
  have h2 := ((hasDerivAt_erfcReal (-x / Real.sqrt 2)).comp x h1).const_mul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : (-x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hsq2, hsqrt]
  field_simp [hs2, hspi]

lemma hasDerivAt_PhiNegReal (x : ℝ) : HasDerivAt PhiNegReal (-stdNormalPdf x) x := by
  unfold PhiNegReal stdNormalPdf
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) x :=
    ((hasDerivAt_id x).div_const (Real.sqrt 2)).congr_deriv (by ring)
  have h2 := ((hasDerivAt_erfcReal (x / Real.sqrt 2)).comp x h1).const_mul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hsq2, hsqrt]
  field_simp [hs2, hspi]

lemma PhiReal_zero : PhiReal 0 = 1 / 2 := by simp [PhiReal, erfcReal_zero]
lemma PhiNegReal_zero : PhiNegReal 0 = 1 / 2 := by simp [PhiNegReal, erfcReal_zero]

lemma PhiNegReal_eq_PhiReal_neg (x : ℝ) : PhiNegReal x = PhiReal (-x) := by
  unfold PhiNegReal PhiReal; simp

lemma PhiReal_neg (x : ℝ) : PhiReal (-x) = 1 - PhiReal x := by
  unfold PhiReal
  have : -(-x) / Real.sqrt 2 = -(-x / Real.sqrt 2) := by ring
  rw [this, erfcReal_neg]; ring

lemma PhiReal_add_PhiNegReal (x : ℝ) : PhiReal x + PhiNegReal x = 1 := by
  rw [PhiNegReal_eq_PhiReal_neg, PhiReal_neg]; ring

lemma tendsto_PhiNegReal_atTop : Tendsto PhiNegReal atTop (𝓝 0) := by
  unfold PhiNegReal
  have hdiv : Tendsto (fun x : ℝ => x / Real.sqrt 2) atTop atTop :=
    Tendsto.atTop_div_const (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) tendsto_id
  simpa using (tendsto_erfcReal_atTop.comp hdiv).const_mul (1 / 2 : ℝ)

lemma tendsto_PhiReal_atTop : Tendsto PhiReal atTop (𝓝 1) := by
  have h : PhiReal = fun x => 1 - PhiNegReal x := funext fun x => by
    linarith [PhiReal_add_PhiNegReal x]
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_PhiNegReal_atTop

lemma tendsto_erfReal_atTop : Tendsto erfReal atTop (𝓝 1) := by
  have h : erfReal = fun x => 1 - erfcReal x := funext erfReal_eq_one_sub_erfcReal
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_erfcReal_atTop

/-! ## 2. Polynomial-Gaussian Integrability, Moments, and Cosine Transforms -/

lemma abs_pow_mul_exp_neg_mul_sq_le (k : ℕ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    |z ^ k * Real.exp (-b * z ^ 2)| ≤
      (1 + (k.factorial : ℝ) * (2 / b) ^ k) * Real.exp (-(b / 2) * z ^ 2) := by
  have hpow : |z| ^ k ≤ 1 + (z ^ 2) ^ k := by
    rcases le_or_gt |z| 1 with h1 | h1
    · have : |z| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg z) h1
      linarith [pow_nonneg (sq_nonneg z) k]
    · have hsq : |z| ≤ z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
      have : |z| ^ k ≤ (z ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg z) hsq k
      linarith
  have hterm : ((b / 2) * z ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((b / 2) * z ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (b / 2) * z ^ 2) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (f := fun i => ((b / 2) * z ^ 2) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem).trans hsum
  have hz2k : (z ^ 2) ^ k ≤ (k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * z ^ 2) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : ((b / 2) * z ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp ((b / 2) * z ^ 2) := by
      have := (div_le_iff₀ hfac).mp hterm; linarith
    rw [mul_pow] at h1
    have hinv : (2 / b) ^ k * (b / 2) ^ k = 1 := by
      rw [← mul_pow]; field_simp [hb.ne']; norm_num
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 / b) ^ k)
    calc (z ^ 2) ^ k = (2 / b) ^ k * (b / 2) ^ k * (z ^ 2) ^ k := by rw [hinv, one_mul]
      _ = (2 / b) ^ k * ((b / 2) ^ k * (z ^ 2) ^ k) := by ring
      _ ≤ (2 / b) ^ k * ((k.factorial : ℝ) * Real.exp ((b / 2) * z ^ 2)) := h2
      _ = (k.factorial : ℝ) * (2 / b) ^ k * Real.exp ((b / 2) * z ^ 2) := by ring
  have h1le : (1 : ℝ) ≤ Real.exp ((b / 2) * z ^ 2) := Real.one_le_exp (by positivity)
  have hcomb : |z| ^ k ≤ (1 + (k.factorial : ℝ) * (2 / b) ^ k) * Real.exp ((b / 2) * z ^ 2) := by
    nlinarith
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |z| ^ k * Real.exp (-b * z ^ 2)
      ≤ ((1 + (k.factorial : ℝ) * (2 / b) ^ k) * Real.exp ((b / 2) * z ^ 2)) *
          Real.exp (-b * z ^ 2) := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
    _ = (1 + (k.factorial : ℝ) * (2 / b) ^ k) * Real.exp (-(b / 2) * z ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrable_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℝ => z ^ k * Real.exp (-b * z ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq (b := b / 2) (by linarith)).const_mul
    (1 + (k.factorial : ℝ) * (2 / b) ^ k)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  simpa [Real.norm_eq_abs] using abs_pow_mul_exp_neg_mul_sq_le k hb z

lemma tendsto_pow_mul_exp_neg_mul_sq_atTop (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z : ℝ => z ^ k * Real.exp (-b * z ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun z : ℝ => -(b / 2) * z ^ 2) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(b / 2) < 0)
      (tendsto_pow_atTop (by norm_num))
  have hexp : Tendsto (fun z : ℝ => (1 + (k.factorial : ℝ) * (2 / b) ^ k) *
      Real.exp (-(b / 2) * z ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (1 + (k.factorial : ℝ) * (2 / b) ^ k)
  refine squeeze_zero_norm (fun z => ?_) hexp
  simpa [Real.norm_eq_abs] using abs_pow_mul_exp_neg_mul_sq_le k hb z

lemma integrable_stdNormalPdf : Integrable stdNormalPdf := by
  unfold stdNormalPdf
  have h := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).div_const
    (Real.sqrt (2 * Real.pi))
  exact h.congr (Eventually.of_forall fun z => by ring_nf)

lemma integrable_pow_mul_stdNormalPdf (k : ℕ) :
    Integrable (fun z : ℝ => z ^ k * stdNormalPdf z) := by
  have h := (integrable_pow_mul_exp_neg_mul_sq k (b := (1 / 2 : ℝ)) (by norm_num)).div_const
    (Real.sqrt (2 * Real.pi))
  exact h.congr (Eventually.of_forall fun z => by unfold stdNormalPdf; ring_nf)

theorem integral_stdNormalPdf : ∫ z : ℝ, stdNormalPdf z = 1 := by
  unfold stdNormalPdf
  rw [integral_div]
  have h : (fun z : ℝ => Real.exp (-(z ^ 2) / 2)) = fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2) :=
    funext fun z => by congr 1; ring
  rw [h, integral_gaussian]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

theorem gaussExpect_const (c : ℝ) : gaussExpect (fun _ => c) = c := by
  unfold gaussExpect
  rw [integral_const_mul, integral_stdNormalPdf, mul_one]

theorem setIntegral_Ioi_stdNormalPdf (M : ℝ) :
    ∫ z in Ioi M, stdNormalPdf z = PhiNegReal M := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := M)
    (fun x _ => hasDerivAt_PhiReal x) integrable_stdNormalPdf.integrableOn
    tendsto_PhiReal_atTop
  linarith [PhiReal_add_PhiNegReal M]

theorem setIntegral_Ioi_mul_stdNormalPdf (M : ℝ) :
    ∫ z in Ioi M, z * stdNormalPdf z = stdNormalPdf M := by
  have hderiv : ∀ x ∈ Ici M, HasDerivAt (fun t => -stdNormalPdf t) (x * stdNormalPdf x) x :=
    fun x _ => (hasDerivAt_stdNormalPdf x).neg.congr_deriv (by ring)
  have htend : Tendsto (fun t => -stdNormalPdf t) atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_neg_mul_sq_atTop 0 (b := (1 / 2 : ℝ)) (by norm_num)
    have h1 : (fun t : ℝ => -stdNormalPdf t) =
        fun t => -(1 / Real.sqrt (2 * Real.pi)) * (t ^ 0 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
      funext t; unfold stdNormalPdf; ring_nf
    rw [h1]
    simpa using h0.const_mul (-(1 / Real.sqrt (2 * Real.pi)))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_pow_mul_stdNormalPdf 1 |>.congr (Eventually.of_forall fun z => by simp)).integrableOn
    htend
  linarith

/-- Standard normal characteristic function (real part):
`∫ z, cos(y z) φ(z) dz = exp(-y²/2)`. -/
theorem gaussExpect_cos (y : ℝ) :
    gaussExpect (fun z => Real.cos (y * z)) = Real.exp (-(y ^ 2) / 2) := by
  unfold gaussExpect
  have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hC := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb y
  have hrhs_re : ((Real.pi / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)).re = Real.sqrt (2 * Real.pi) := by
    have h2pi : (Real.pi / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Complex.ofReal_re, ← Real.sqrt_eq_rpow]
  have hpt : ∀ z : ℝ, (Complex.exp (-(1 / 2 : ℂ) * ((z : ℂ) + (y : ℂ) * Complex.I) ^ 2)).re =
      Real.exp (y ^ 2 / 2) * Real.exp (-(z ^ 2) / 2) * Real.cos (y * z) := by
    intro z
    have hexp : -(1 / 2 : ℂ) * ((z : ℂ) + (y : ℂ) * Complex.I) ^ 2 =
        (((y ^ 2 / 2 - z ^ 2 / 2 : ℝ) : ℂ) + (-(y * z) : ℝ) * Complex.I) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_mul_I, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im]
    simp only [mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg]
    rw [sub_eq_add_neg, Real.exp_add, show -(z ^ 2 / 2) = -(z ^ 2) / 2 by ring]
  have hintC := GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I hb y
  have hre_int : (∫ z : ℝ, Complex.exp (-(1 / 2 : ℂ) * ((z : ℂ) + (y : ℂ) * Complex.I) ^ 2)).re =
      ∫ z : ℝ, (Complex.exp (-(1 / 2 : ℂ) * ((z : ℂ) + (y : ℂ) * Complex.I) ^ 2)).re :=
    (Complex.reCLM.integral_comp_comm hintC).symm
  rw [hC, hrhs_re] at hre_int
  simp_rw [hpt] at hre_int
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Real.exp (y ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : ∫ z : ℝ, Real.exp (y ^ 2 / 2) * Real.exp (-(z ^ 2) / 2) * Real.cos (y * z) =
      Real.exp (y ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
        ∫ z : ℝ, Real.cos (y * z) * stdNormalPdf z := by
    rw [← integral_const_mul]
    congr 1; funext z; unfold stdNormalPdf; field_simp [hs]
  rw [hmul] at hre_int
  have hsolve : ∫ z : ℝ, Real.cos (y * z) * stdNormalPdf z = (Real.exp (y ^ 2 / 2))⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero hexp_ne hs)
    rw [← hre_int]; field_simp [hexp_ne, hs]
  rw [hsolve, ← Real.exp_neg]; congr 1; ring

/-- Half-line Gaussian cosine integral: for `τ > 0` and `x : ℝ`,
`(1 / π) ∫_{t > 0} cos(t x) exp(-τ² t² / 2) dt = (1 / τ) φ(x / τ)`. -/
theorem integral_Ioi_cos_mul_exp_neg_sq {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
      (1 / τ) * stdNormalPdf (x / τ) := by
  have hb : 0 < τ ^ 2 / 2 := by positivity
  have hint_all : Integrable (fun t : ℝ => Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) := by
    have hexp : Integrable (fun t : ℝ => Real.exp (-(τ ^ 2 * t ^ 2) / 2)) :=
      (integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by congr 1; ring)
    refine hexp.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have heven : ∫ t in Ioi (0 : ℝ), Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
      (1 / 2 : ℝ) * ∫ t : ℝ, Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
    have hneg : ∫ t in Iic (0 : ℝ), Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
        ∫ t in Ioi (0 : ℝ), Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
      have hcomp := integral_comp_neg_Ioi (0 : ℝ)
        (fun t : ℝ => Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [neg_mul, Real.cos_neg, neg_sq]
    have htot : ∫ t : ℝ, Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
        (∫ t in Iic (0 : ℝ), Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) +
        (∫ t in Ioi (0 : ℝ), Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
    linarith
  have hsub : ∫ t : ℝ, Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
      (Real.sqrt (2 * Real.pi) / τ) * Real.exp (-((x / τ) ^ 2) / 2) := by
    have h1 := Measure.integral_comp_mul_left
      (fun u : ℝ => Real.cos ((x / τ) * u) * Real.exp (-(u ^ 2) / 2)) τ
    have hpt : (fun t : ℝ => Real.cos ((x / τ) * (τ * t)) * Real.exp (-((τ * t) ^ 2) / 2)) =
        fun t => Real.cos (t * x) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
      funext t; congr 1
      · congr 1; field_simp [hτ.ne']
      · congr 1; ring
    rw [hpt, abs_of_pos (inv_pos.mpr hτ), smul_eq_mul] at h1
    rw [h1]
    have hcos := gaussExpect_cos (x / τ)
    unfold gaussExpect stdNormalPdf at hcos
    have hrew : (fun u : ℝ => Real.cos ((x / τ) * u) * (Real.exp (-(u ^ 2) / 2) / Real.sqrt (2 * Real.pi))) =
        fun u => (Real.cos ((x / τ) * u) * Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi) :=
      funext fun u => by ring
    rw [hrew, integral_div] at hcos
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hval : ∫ u : ℝ, Real.cos ((x / τ) * u) * Real.exp (-(u ^ 2) / 2) =
        Real.sqrt (2 * Real.pi) * Real.exp (-((x / τ) ^ 2) / 2) := by
      have := (div_eq_iff hs).mp hcos; linarith
    rw [hval]; field_simp [hτ.ne']
  rw [heven, hsub]
  unfold stdNormalPdf
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  field_simp [hpi, hτ.ne', hs]
  rw [show Real.pi * 2 = 2 * Real.pi by ring, hsq]

/-- Characteristic function of a Rademacher sum: `E[cos(t · ∑ u_i x_i)] = ∏ cos(t u_i)`. -/
theorem E_cos_radSum {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (t : ℝ) :
    E (fun x => Real.cos (t * radSum u x)) = ∏ i, Real.cos (t * u i) := by
  suffices h : ∀ (α : Type _) [Fintype α] [DecidableEq α] (b : α → ℝ) (θ : ℝ),
      E (fun x => Real.cos (t * radSum b x + θ)) = Real.cos θ * ∏ i, Real.cos (t * b i) by
    simpa using h ι u 0
  intro α _ _
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (b : α → ℝ) (θ : ℝ),
      E (fun x => Real.cos (t * radSum b x + θ)) = Real.cos θ * ∏ i, Real.cos (t * b i))
    ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα b θ
    have h1 := hα (b ∘ e) θ
    have hrad : ∀ x : α → Bool, radSum (b ∘ e) x = radSum b (x ∘ e.symm) := fun x => by
      unfold radSum
      exact Fintype.sum_equiv e _ _ fun i => by simp
    simp_rw [hrad] at h1
    rw [E_comp_equiv e (fun y => Real.cos (t * radSum b y + θ))] at h1
    rw [h1]; congr 1
    exact Equiv.prod_comp e (fun j => Real.cos (t * b j))
  · intro α _ _ _ b θ
    let x₀ : α → Bool := fun i => IsEmpty.elim ‹IsEmpty α› i
    rw [E_of_isEmpty _ x₀]; simp [radSum]
  · intro α _ _ ih b θ
    rw [E_option]
    have hT : (fun x : α → Bool => Real.cos (t * radSum b (ocons true x) + θ)) =
        fun x => Real.cos (t * radSum (fun i => b (some i)) x + (θ + t * b none)) := by
      funext x; rw [radSum_ocons]; simp [sgn]; congr 1; ring
    have hF : (fun x : α → Bool => Real.cos (t * radSum b (ocons false x) + θ)) =
        fun x => Real.cos (t * radSum (fun i => b (some i)) x + (θ - t * b none)) := by
      funext x; rw [radSum_ocons]; simp [sgn]; congr 1; ring
    rw [hT, hF, ih (fun i => b (some i)) (θ + t * b none),
      ih (fun i => b (some i)) (θ - t * b none), Fintype.prod_option]
    have htrig : (Real.cos (θ + t * b none) + Real.cos (θ - t * b none)) / 2 =
        Real.cos θ * Real.cos (t * b none) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    calc (Real.cos (θ + t * b none) * ∏ i, Real.cos (t * b (some i)) +
          Real.cos (θ - t * b none) * ∏ i, Real.cos (t * b (some i))) / 2
        = ((Real.cos (θ + t * b none) + Real.cos (θ - t * b none)) / 2) *
            ∏ i, Real.cos (t * b (some i)) := by ring
      _ = Real.cos θ * (Real.cos (t * b none) * ∏ i, Real.cos (t * b (some i))) := by
            rw [htrig]; ring

/-! ## 3. Closed Form and Master Fourier Identity for `symPosPartGauss` -/

lemma integrable_posPart_affine_mul_stdNormalPdf (a b : ℝ) :
    Integrable (fun z : ℝ => posPart (a + b * z) * stdNormalPdf z) := by
  have hdom : Integrable (fun z : ℝ => (|a| + |b| * (1 + z ^ 2)) * stdNormalPdf z) := by
    have h0 := integrable_stdNormalPdf.const_mul (|a| + |b|)
    have h2 := (integrable_pow_mul_stdNormalPdf 2).const_mul |b|
    exact (h0.add h2).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold posPart; fun_prop))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
  have h1 : |posPart (a + b * z)| ≤ |a| + |b| * |z| := by
    unfold posPart
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by calc a + b * z ≤ |a + b * z| := le_abs_self _
      _ ≤ |a| + |b * z| := abs_add_le _ _
      _ = |a| + |b| * |z| := by rw [abs_mul]) (by positivity)
  have hz : |z| ≤ 1 + z ^ 2 := by
    rcases le_or_gt |z| 1 with h | h
    · linarith [sq_nonneg z]
    · rw [← sq_abs]; nlinarith [abs_nonneg z]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg b]) (stdNormalPdf_nonneg z)

/-- Exact closed form of `E_Z[(a + τ Z)_+]` for `τ > 0`:
`E_Z[(a + τ Z)_+] = a Φ(a / τ) + τ φ(a / τ)`. -/
theorem gaussExpect_posPart_affine (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gaussExpect (fun z => posPart (a + τ * z)) =
      a * PhiReal (a / τ) + τ * stdNormalPdf (a / τ) := by
  unfold gaussExpect posPart
  have hM : (fun z : ℝ => max (a + τ * z) 0 * stdNormalPdf z) =
      Set.indicator (Ioi (-a / τ)) (fun z => (a + τ * z) * stdNormalPdf z) := by
    funext z
    by_cases hz : -a / τ < z
    · have hpos : 0 < a + τ * z := by
        have := (div_lt_iff₀ hτ).mp hz; linarith
      simp [Set.mem_Ioi.mpr hz, max_eq_left hpos.le]
    · have hnp : a + τ * z ≤ 0 := by
        have hle : z ≤ -a / τ := le_of_not_gt hz
        have := (le_div_iff₀ hτ).mp hle; linarith
      simp [hz, max_eq_right hnp]
  rw [hM, integral_indicator measurableSet_Ioi]
  have hint_a : IntegrableOn (fun z : ℝ => a * stdNormalPdf z) (Ioi (-a / τ)) volume :=
    (integrable_stdNormalPdf.const_mul a).integrableOn
  have hint_z : IntegrableOn (fun z : ℝ => τ * (z * stdNormalPdf z)) (Ioi (-a / τ)) volume :=
    ((integrable_pow_mul_stdNormalPdf 1 |>.congr (Eventually.of_forall fun z => by simp)).const_mul τ).integrableOn
  have hsplit : (fun z : ℝ => (a + τ * z) * stdNormalPdf z) =
      fun z => a * stdNormalPdf z + τ * (z * stdNormalPdf z) := funext fun z => by ring
  rw [hsplit, integral_add hint_a hint_z, integral_const_mul, integral_const_mul,
    setIntegral_Ioi_stdNormalPdf, setIntegral_Ioi_mul_stdNormalPdf,
    show -a / τ = -(a / τ) by ring, PhiNegReal_eq_PhiReal_neg, neg_neg, stdNormalPdf_neg]

theorem gaussExpect_posPart_sub_eq_add (a τ : ℝ) :
    gaussExpect (fun z => posPart (a - τ * z)) = gaussExpect (fun z => posPart (a + τ * z)) := by
  unfold gaussExpect
  have hcomp := Measure.integral_comp_mul_left (fun z : ℝ => posPart (a + τ * z) * stdNormalPdf z) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
  rw [← hcomp]
  congr 1; funext z
  rw [show (-1 : ℝ) * z = -z by ring, stdNormalPdf_neg]; congr 2; ring

theorem gaussExpect_posPart_sub (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gaussExpect (fun z => posPart (a - τ * z)) =
      a * PhiReal (a / τ) + τ * stdNormalPdf (a / τ) := by
  rw [gaussExpect_posPart_sub_eq_add, gaussExpect_posPart_affine a hτ]

/-- Exact closed form of `symPosPartGauss m τ w` for `τ > 0`. -/
theorem symPosPartGauss_eq (m : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    symPosPartGauss m τ w =
      (w - m) * PhiReal ((w - m) / τ) + τ * stdNormalPdf ((w - m) / τ) +
      ((-w - m) * PhiReal ((-w - m) / τ) + τ * stdNormalPdf ((-w - m) / τ)) := by
  unfold symPosPartGauss gaussExpect
  have hrew : (fun z : ℝ => (posPart (w - (m + τ * z)) + posPart (-w - (m + τ * z))) * stdNormalPdf z) =
      fun z => posPart ((w - m) - τ * z) * stdNormalPdf z +
        posPart ((-w - m) - τ * z) * stdNormalPdf z := by
    funext z; ring_nf
  rw [hrew, integral_add
    (by simpa [sub_eq_add_neg, neg_mul] using integrable_posPart_affine_mul_stdNormalPdf (w - m) (-τ))
    (by simpa [sub_eq_add_neg, neg_mul] using integrable_posPart_affine_mul_stdNormalPdf (-w - m) (-τ))]
  exact congrArg₂ (· + ·) (gaussExpect_posPart_sub (w - m) hτ) (gaussExpect_posPart_sub (-w - m) hτ)

/-- Value at `w = 0`: `symPosPartGauss m τ 0 = 2 (τ φ(m/τ) - m Φ(-m/τ))`. -/
theorem symPosPartGauss_at_zero (m : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    symPosPartGauss m τ 0 = 2 * (τ * stdNormalPdf (m / τ) - m * PhiNegReal (m / τ)) := by
  rw [symPosPartGauss_eq m hτ 0]
  have h1 : (0 - m) / τ = -(m / τ) := by ring
  have h2 : (-0 - m) / τ = -(m / τ) := by ring
  rw [h1, h2, ← PhiNegReal_eq_PhiReal_neg, stdNormalPdf_neg]; ring

/-- For `m ≥ 0`, `symPosPartGauss m s w = E_Z[(|w + s Z| - m)_+]`. -/
theorem symPosPartGauss_eq_expect_abs_sub {m : ℝ} (hm : 0 ≤ m) (s w : ℝ) :
    symPosPartGauss m s w = gaussExpect (fun z => posPart (|w + s * z| - m)) := by
  have hpt : ∀ u : ℝ, posPart (|u| - m) = posPart (u - m) + posPart (-u - m) := by
    intro u; unfold posPart
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, max_eq_right (by linarith : -u - m ≤ 0), add_zero]
    · rw [abs_of_nonpos hu, max_eq_right (by linarith : u - m ≤ 0), zero_add]
  unfold symPosPartGauss gaussExpect
  have h1 : (fun z : ℝ => (posPart (w - (m + s * z)) + posPart (-w - (m + s * z))) * stdNormalPdf z) =
      fun z => posPart ((w - m) - s * z) * stdNormalPdf z +
        posPart ((-w - m) - s * z) * stdNormalPdf z := by
    funext z; ring_nf
  have h2 : (fun z : ℝ => posPart (|w + s * z| - m) * stdNormalPdf z) =
      fun z => posPart ((w - m) + s * z) * stdNormalPdf z +
        posPart ((-w - m) - s * z) * stdNormalPdf z := by
    funext z; rw [hpt]; ring_nf
  rw [h1, h2,
    integral_add
      (by simpa [sub_eq_add_neg, neg_mul] using integrable_posPart_affine_mul_stdNormalPdf (w - m) (-s))
      (by simpa [sub_eq_add_neg, neg_mul] using integrable_posPart_affine_mul_stdNormalPdf (-w - m) (-s)),
    integral_add
      (integrable_posPart_affine_mul_stdNormalPdf (w - m) s)
      (by simpa [sub_eq_add_neg, neg_mul] using integrable_posPart_affine_mul_stdNormalPdf (-w - m) (-s))]
  congr 1
  exact gaussExpect_posPart_sub_eq_add (w - m) s

/-- At `m = 0`, `symPosPartGauss 0 s w = E_Z[|w + s Z|]`. -/
theorem symPosPartGauss_zero_m (s w : ℝ) :
    symPosPartGauss 0 s w = gaussExpect (fun z => |w + s * z|) := by
  rw [symPosPartGauss_eq_expect_abs_sub le_rfl s w]
  unfold gaussExpect posPart
  congr 1; funext z; dsimp only
  rw [sub_zero, max_eq_left (abs_nonneg _)]

/-- `E_Z[|s Z|] = a₀ s` for `s > 0`. -/
theorem gaussExpect_abs_mul {s : ℝ} (hs : 0 < s) :
    gaussExpect (fun z => |s * z|) = a0 * s := by
  have h := symPosPartGauss_zero_m s 0
  simp only [zero_add] at h
  rw [← h, symPosPartGauss_at_zero 0 hs, zero_div, zero_mul, sub_zero,
    a0_eq_two_mul_stdNormalPdf_zero]
  ring

/-- `E_Z[|Z|] = a₀`. -/
theorem gaussExpect_abs : gaussExpect (fun z => |z|) = a0 := by
  have h := gaussExpect_abs_mul (s := 1) one_pos
  simpa using h

lemma hasDerivAt_symPosPartGauss (m : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    HasDerivAt (symPosPartGauss m τ) (PhiReal ((w - m) / τ) - PhiReal ((-w - m) / τ)) w := by
  have hfn : symPosPartGauss m τ = fun x =>
      (x - m) * PhiReal ((x - m) / τ) + τ * stdNormalPdf ((x - m) / τ) +
      ((-x - m) * PhiReal ((-x - m) / τ) + τ * stdNormalPdf ((-x - m) / τ)) :=
    funext (symPosPartGauss_eq m hτ)
  rw [hfn]
  have hlin1 : HasDerivAt (fun x : ℝ => (x - m) / τ) (1 / τ) w := by
    simpa using ((hasDerivAt_id w).sub_const m).div_const τ
  have hlin2 : HasDerivAt (fun x : ℝ => (-x - m) / τ) (-(1 / τ)) w := by
    have := ((hasDerivAt_id w).neg.sub_const m).div_const τ
    exact this.congr_deriv (by ring)
  have hA : HasDerivAt (fun x : ℝ => (x - m) * PhiReal ((x - m) / τ) + τ * stdNormalPdf ((x - m) / τ))
      (PhiReal ((w - m) / τ)) w := by
    have h1 := ((hasDerivAt_id w).sub_const m).mul ((hasDerivAt_PhiReal ((w - m) / τ)).comp w hlin1)
    have h2 := ((hasDerivAt_stdNormalPdf ((w - m) / τ)).comp w hlin1).const_mul τ
    refine (h1.add h2).congr_deriv ?_
    simp only [Function.comp_apply, id_eq]; field_simp [hτ.ne']; ring
  have hB : HasDerivAt (fun x : ℝ => (-x - m) * PhiReal ((-x - m) / τ) + τ * stdNormalPdf ((-x - m) / τ))
      (-PhiReal ((-w - m) / τ)) w := by
    have h1 := ((hasDerivAt_id w).neg.sub_const m).mul ((hasDerivAt_PhiReal ((-w - m) / τ)).comp w hlin2)
    have h2 := ((hasDerivAt_stdNormalPdf ((-w - m) / τ)).comp w hlin2).const_mul τ
    refine (h1.add h2).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply, id_eq]; field_simp [hτ.ne']; ring
  exact (hA.add hB).congr_deriv (by ring)

lemma hasDerivAt_symPosPartGauss_deriv (m : ℝ) {τ : ℝ} (w : ℝ) :
    HasDerivAt (fun x => PhiReal ((x - m) / τ) - PhiReal ((-x - m) / τ))
      ((1 / τ) * stdNormalPdf ((w - m) / τ) + (1 / τ) * stdNormalPdf ((-w - m) / τ)) w := by
  have hlin1 : HasDerivAt (fun x : ℝ => (x - m) / τ) (1 / τ) w := by
    simpa using ((hasDerivAt_id w).sub_const m).div_const τ
  have hlin2 : HasDerivAt (fun x : ℝ => (-x - m) / τ) (-(1 / τ)) w := by
    exact (((hasDerivAt_id w).neg.sub_const m).div_const τ).congr_deriv (by ring)
  have h1 := (hasDerivAt_PhiReal ((w - m) / τ)).comp w hlin1
  have h2 := (hasDerivAt_PhiReal ((-w - m) / τ)).comp w hlin2
  exact (h1.sub h2).congr_deriv (by ring)

lemma abs_one_sub_cos_le_sq_div_two (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hnn : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  rw [abs_of_nonneg hnn]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have htrig : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hc := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at hc
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  nlinarith

lemma integrableOn_one_sub_cos_div_sq_mul_exp (m : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    IntegrableOn (fun t : ℝ =>
      ((1 - Real.cos (t * w)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume := by
  have hb : 0 < τ ^ 2 / 2 := by positivity
  have hexp : IntegrableOn (fun t : ℝ => (w ^ 2 / 2) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume :=
    (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by congr 1; ring)).const_mul
      (w ^ 2 / 2)).integrableOn
  refine hexp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
    abs_of_pos (Real.exp_pos _), show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
  have h1 : |1 - Real.cos (t * w)| / t ^ 2 ≤ w ^ 2 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos ht)]
    have := abs_one_sub_cos_le_sq_div_two (t * w)
    linarith [show (t * w) ^ 2 / 2 = w ^ 2 / 2 * t ^ 2 by ring]
  have h2 : |1 - Real.cos (t * w)| / t ^ 2 * |Real.cos (m * t)| ≤ w ^ 2 / 2 :=
    (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- **Master Fourier Representation:** for every `m : ℝ`, `τ > 0`, and `w : ℝ`,
`S(m, τ; w) = S(m, τ; 0) + (2 / π) ∫_{t > 0} ((1 - cos(t w)) / t²) cos(m t) exp(-τ² t² / 2) dt`. -/
theorem symPosPartGauss_fourier (m : ℝ) {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    symPosPartGauss m τ w = symPosPartGauss m τ 0 +
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((1 - Real.cos (t * w)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
  let F : ℝ → ℝ := fun x =>
    (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
      ((1 - Real.cos (t * x)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)
  let F1 : ℝ → ℝ := fun x =>
    (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
      (Real.sin (t * x) / t) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)
  have hb : 0 < τ ^ 2 / 2 := by positivity
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by congr 1; ring)).integrableOn
  -- First derivative of `F`: `F'(x) = F1(x)`.
  have hF' : ∀ x : ℝ, HasDerivAt F (F1 x) x := by
    intro x
    let R : ℝ := |x| + 1
    have hmem : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x one_pos
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun y t => ((1 - Real.cos (t * y)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (F' := fun y t => (Real.sin (t * y) / t) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (bound := fun t => R * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      hmem
      (Eventually.of_forall fun y => by fun_prop)
      (integrableOn_one_sub_cos_div_sq_mul_exp m hτ x)
      (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
          show |t| = t from abs_of_pos ht]
        have hyR : |y| ≤ R := by
          have hd : |y - x| < 1 := by simpa [Real.dist_eq] using hy
          have := abs_sub_abs_le_abs_sub y x
          dsimp [R]; linarith
        have hsin : |Real.sin (t * y)| / t ≤ R := by
          rw [div_le_iff₀ ht]
          calc |Real.sin (t * y)| ≤ |t * y| := Real.abs_sin_le_abs
            _ = t * |y| := by rw [abs_mul, abs_of_pos ht]
            _ ≤ t * R := mul_le_mul_of_nonneg_left hyR ht.le
            _ = R * t := by ring
        have h2 : |Real.sin (t * y)| / t * |Real.cos (m * t)| ≤ R :=
          (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) ht.le) (Real.abs_cos_le_one _)).trans hsin
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      (hexp_int.const_mul R)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y _ => by
        have ht0 : t ≠ 0 := ht.ne'
        have h1 : HasDerivAt (fun z : ℝ => 1 - Real.cos (t * z)) (Real.sin (t * y) * t) y := by
          have hc := (Real.hasDerivAt_cos (t * y)).comp y ((hasDerivAt_id y).const_mul t)
          exact ((hasDerivAt_const y (1 : ℝ)).sub hc).congr_deriv (by ring)
        refine (((h1.div_const (t ^ 2)).mul_const (Real.cos (m * t))).mul_const
          (Real.exp (-(τ ^ 2 * t ^ 2) / 2))).congr_deriv ?_
        field_simp [ht0])
    exact hdiff.2.const_mul (2 / Real.pi)
  -- Second derivative: `F1'(x) = (1/τ) φ((x - m)/τ) + (1/τ) φ((-x - m)/τ)`.
  have hF1' : ∀ x : ℝ, HasDerivAt F1
      ((1 / τ) * stdNormalPdf ((x - m) / τ) + (1 / τ) * stdNormalPdf ((-x - m) / τ)) x := by
    intro x
    have hF1_int : IntegrableOn (fun t : ℝ =>
        (Real.sin (t * x) / t) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume := by
      refine (hexp_int.const_mul |x|).mono' (by fun_prop)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t| = t from abs_of_pos ht]
      have hsin : |Real.sin (t * x)| / t ≤ |x| := by
        rw [div_le_iff₀ ht]
        calc |Real.sin (t * x)| ≤ |t * x| := Real.abs_sin_le_abs
          _ = |x| * t := by rw [abs_mul, abs_of_pos ht]; ring
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (div_nonneg (abs_nonneg _) ht.le) (Real.abs_cos_le_one _)).trans hsin)
        (Real.exp_pos _).le
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun y t => (Real.sin (t * y) / t) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (F' := fun y t => Real.cos (t * y) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (bound := fun t => Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (s := univ) univ_mem
      (Eventually.of_forall fun y => by fun_prop)
      hF1_int
      (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ y _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hcc : |Real.cos (t * y)| * |Real.cos (m * t)| ≤ 1 := by
          calc |Real.cos (t * y)| * |Real.cos (m * t)|
              ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact mul_le_of_le_one_left (Real.exp_pos _).le hcc)
      hexp_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht y _ => by
        have ht0 : t ≠ 0 := ht.ne'
        have h1 : HasDerivAt (fun z : ℝ => Real.sin (t * z)) (Real.cos (t * y) * t) y :=
          ((Real.hasDerivAt_sin (t * y)).comp y ((hasDerivAt_id y).const_mul t)).congr_deriv (by ring)
        refine (((h1.div_const t).mul_const (Real.cos (m * t))).mul_const
          (Real.exp (-(τ ^ 2 * t ^ 2) / 2))).congr_deriv ?_
        field_simp [ht0])
    have heval : (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        Real.cos (t * x) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
        (1 / τ) * stdNormalPdf ((x - m) / τ) + (1 / τ) * stdNormalPdf ((-x - m) / τ) := by
      have hprod : (fun t : ℝ => Real.cos (t * x) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) =
          fun t => (1 / 2 : ℝ) * (Real.cos (t * (x - m)) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) +
            (1 / 2 : ℝ) * (Real.cos (t * (x + m)) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) := by
        funext t
        have hsub := Real.cos_sub (t * x) (m * t)
        have hadd := Real.cos_add (t * x) (m * t)
        have h1 : t * (x - m) = t * x - m * t := by ring
        have h2 : t * (x + m) = t * x + m * t := by ring
        rw [h1, h2, hsub, hadd]; ring
      have hint_c : ∀ a : ℝ, IntegrableOn
          (fun t : ℝ => (1 / 2 : ℝ) * (Real.cos (t * a) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)))
          (Ioi (0 : ℝ)) volume := fun a => by
        refine (hexp_int.const_mul (1 / 2)).mono' (by fun_prop)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)) (by norm_num)
      rw [hprod, integral_add (hint_c (x - m)) (hint_c (x + m)),
        integral_const_mul, integral_const_mul]
      have hA := integral_Ioi_cos_mul_exp_neg_sq hτ (x - m)
      have hB := integral_Ioi_cos_mul_exp_neg_sq hτ (x + m)
      have hneg : stdNormalPdf ((x + m) / τ) = stdNormalPdf ((-x - m) / τ) := by
        rw [← stdNormalPdf_neg]; congr 1; ring
      rw [hneg] at hB
      have hcomb : (2 / Real.pi) *
          ((1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), Real.cos (t * (x - m)) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) +
           (1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), Real.cos (t * (x + m)) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))) =
          (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), Real.cos (t * (x - m)) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) +
          (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), Real.cos (t * (x + m)) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) := by
        ring
      rw [hcomb, hA, hB]
    rw [← heval]
    exact hdiff.2.const_mul (2 / Real.pi)
  -- Compare derivatives: `F1 x = PhiReal ((x - m)/τ) - PhiReal ((-x - m)/τ)`.
  have hF1_eq : ∀ x : ℝ, F1 x = PhiReal ((x - m) / τ) - PhiReal ((-x - m) / τ) := by
    let D1 : ℝ → ℝ := fun x => F1 x - (PhiReal ((x - m) / τ) - PhiReal ((-x - m) / τ))
    have hD1' : ∀ x, HasDerivAt D1 0 x := fun x =>
      ((hF1' x).sub (hasDerivAt_symPosPartGauss_deriv m x)).congr_deriv (by ring)
    have hD1_const : ∀ x, D1 x = D1 0 := fun x =>
      is_const_of_deriv_eq_zero (fun y => (hD1' y).differentiableAt) (fun y => (hD1' y).deriv) x 0
    have hD1_0 : D1 0 = 0 := by simp [D1, F1]
    intro x
    have := (hD1_const x).trans hD1_0
    dsimp [D1] at this; linarith
  -- Compare primitives: `symPosPartGauss m τ w - symPosPartGauss m τ 0 = F w`.
  let D : ℝ → ℝ := fun x => symPosPartGauss m τ x - (symPosPartGauss m τ 0 + F x)
  have hD' : ∀ x, HasDerivAt D 0 x := fun x => by
    have h1 := hasDerivAt_symPosPartGauss m hτ x
    have h2 := (hasDerivAt_const x (symPosPartGauss m τ 0)).add (hF' x)
    rw [hF1_eq x] at h2
    exact (h1.sub h2).congr_deriv (by ring)
  have hD_const : D w = D 0 :=
    is_const_of_deriv_eq_zero (fun y => (hD' y).differentiableAt) (fun y => (hD' y).deriv) w 0
  have hD_0 : D 0 = 0 := by simp [D, F]
  have hDw : D w = 0 := hD_const.trans hD_0
  dsimp [D, F] at hDw
  linarith

/-- Gaussian evaluation of the Master Fourier integral (via 1D calculus in `v ∈ [0, 1]`):
`S(m, √(1 + τ²); 0) = S(m, τ; 0) + (2 / π) ∫_{t > 0} ((1 - exp(-t²/2)) / t²) cos(m t) exp(-τ² t² / 2) dt`. -/
theorem symPosPartGauss_sigma_fourier (m : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    symPosPartGauss m (Real.sqrt (1 + τ ^ 2)) 0 = symPosPartGauss m τ 0 +
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  let A : ℝ → ℝ := fun v =>
    2 * (Real.sqrt (v + τ ^ 2) * stdNormalPdf (m / Real.sqrt (v + τ ^ 2)) -
      m * PhiNegReal (m / Real.sqrt (v + τ ^ 2)))
  let B : ℝ → ℝ := fun v =>
    (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
      ((1 - Real.exp (-(v * t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)
  have hA_deriv : ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivAt A ((1 / Real.sqrt (v + τ ^ 2)) * stdNormalPdf (m / Real.sqrt (v + τ ^ 2))) v := by
    intro v hv
    have hvτ : 0 < v + τ ^ 2 := by linarith [hv.1]
    set s := Real.sqrt (v + τ ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hvτ
    have hs_deriv : HasDerivAt (fun u => Real.sqrt (u + τ ^ 2)) (1 / (2 * s)) v := by
      have h1 := ((hasDerivAt_id v).add_const (τ ^ 2)).sqrt hvτ.ne'
      exact h1.congr_deriv (by simp only [id_eq, s])
    have hq_deriv : HasDerivAt (fun u => m / Real.sqrt (u + τ ^ 2)) (-m / (2 * s ^ 3)) v := by
      have h1 := (hasDerivAt_const v m).div hs_deriv hs.ne'
      refine h1.congr_deriv ?_
      simp only [s]; field_simp [hs.ne']; ring
    have hphi := (hasDerivAt_stdNormalPdf (m / s)).comp v hq_deriv
    have hPhi := (hasDerivAt_PhiNegReal (m / s)).comp v hq_deriv
    have hterm1 := hs_deriv.mul hphi
    have hterm2 := hPhi.const_mul m
    refine ((hterm1.sub hterm2).const_mul 2).congr_deriv ?_
    simp only [Function.comp_apply, s]; field_simp [hs.ne']; ring
  have hB_deriv : ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivAt B ((1 / Real.sqrt (v + τ ^ 2)) * stdNormalPdf (m / Real.sqrt (v + τ ^ 2))) v := by
    intro v hv
    have hvτ : 0 < v + τ ^ 2 := by linarith [hv.1]
    let ε : ℝ := τ ^ 2 / 4
    have hε : 0 < ε := by positivity
    have hmem : Metric.ball v ε ∈ 𝓝 v := Metric.ball_mem_nhds v hε
    have hb_dom : 0 < τ ^ 2 / 4 := by positivity
    have hdom_int : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(τ ^ 2 / 4) * t ^ 2))
        (Ioi (0 : ℝ)) volume :=
      ((integrable_exp_neg_mul_sq hb_dom).const_mul (1 / 2)).integrableOn
    have hF_int : IntegrableOn (fun t : ℝ =>
        ((1 - Real.exp (-(v * t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume := by
      have hexp : IntegrableOn (fun t : ℝ => (v / 2) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
          (Ioi (0 : ℝ)) volume :=
        (((integrable_exp_neg_mul_sq (by positivity : 0 < τ ^ 2 / 2)).congr
          (Eventually.of_forall fun t => by congr 1; ring)).const_mul (v / 2)).integrableOn
      refine hexp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
        show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
      have h1 : |1 - Real.exp (-(v * t ^ 2) / 2)| / t ^ 2 ≤ v / 2 := by
        have hnn : 0 ≤ v * t ^ 2 / 2 := by nlinarith [hv.1, sq_nonneg t]
        have hle1 : Real.exp (-(v * t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hge : 1 - v * t ^ 2 / 2 ≤ Real.exp (-(v * t ^ 2) / 2) := by
          have := Real.add_one_le_exp (-(v * t ^ 2) / 2); linarith
        rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]
        linarith
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1)
        (Real.exp_pos _).le
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun u t => ((1 - Real.exp (-(u * t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (F' := fun u t => (1 / 2 : ℝ) * Real.cos (m * t) * Real.exp (-((u + τ ^ 2) * t ^ 2) / 2))
      (bound := fun t => (1 / 2 : ℝ) * Real.exp (-(τ ^ 2 / 4) * t ^ 2))
      hmem
      (Eventually.of_forall fun u => by fun_prop)
      hF_int
      (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ u hu => by
        have hu_lo : -(τ ^ 2 / 4) < u := by
          have hd : |u - v| < τ ^ 2 / 4 := by simpa [Real.dist_eq, ε] using hu
          have := (abs_lt.mp hd).1
          linarith [hv.1]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (-((u + τ ^ 2) * t ^ 2) / 2) ≤ Real.exp (-(τ ^ 2 / 4) * t ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
        calc (1 / 2 : ℝ) * |Real.cos (m * t)| * Real.exp (-((u + τ ^ 2) * t ^ 2) / 2)
            ≤ (1 / 2 : ℝ) * 1 * Real.exp (-(τ ^ 2 / 4) * t ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by norm_num))
                hexp_le (Real.exp_pos _).le (by norm_num)
          _ = (1 / 2 : ℝ) * Real.exp (-(τ ^ 2 / 4) * t ^ 2) := by ring)
      hdom_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht u _ => by
        have ht0 : t ≠ 0 := ht.ne'
        have hlin : HasDerivAt (fun z : ℝ => -(z * t ^ 2) / 2) (-(t ^ 2) / 2) u := by
          have := ((hasDerivAt_id u).mul_const (t ^ 2)).neg.div_const 2
          exact this.congr_deriv (by ring)
        have hex := (Real.hasDerivAt_exp (-(u * t ^ 2) / 2)).comp u hlin
        have hsub := (hasDerivAt_const u (1 : ℝ)).sub hex
        refine (((hsub.div_const (t ^ 2)).mul_const (Real.cos (m * t))).mul_const
          (Real.exp (-(τ ^ 2 * t ^ 2) / 2))).congr_deriv ?_
        have headd : Real.exp (-(u * t ^ 2) / 2) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
            Real.exp (-((u + τ ^ 2) * t ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hcalc : (0 - Real.exp (-(u * t ^ 2) / 2) * (-(t ^ 2) / 2)) / t ^ 2 * Real.cos (m * t) *
            Real.exp (-(τ ^ 2 * t ^ 2) / 2) =
            (1 / 2 : ℝ) * Real.cos (m * t) *
              (Real.exp (-(u * t ^ 2) / 2) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) := by
          field_simp [ht0]; ring
        rw [hcalc, headd])
    have heval : (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        (1 / 2 : ℝ) * Real.cos (m * t) * Real.exp (-((v + τ ^ 2) * t ^ 2) / 2) =
        (1 / Real.sqrt (v + τ ^ 2)) * stdNormalPdf (m / Real.sqrt (v + τ ^ 2)) := by
      have hrew : (fun t : ℝ => (1 / 2 : ℝ) * Real.cos (m * t) * Real.exp (-((v + τ ^ 2) * t ^ 2) / 2)) =
          fun t => (1 / 2 : ℝ) * (Real.cos (t * m) * Real.exp (-((Real.sqrt (v + τ ^ 2)) ^ 2 * t ^ 2) / 2)) := by
        funext t
        rw [Real.sq_sqrt hvτ.le, mul_comm m t]; ring
      rw [hrew, integral_const_mul]
      have hI := integral_Ioi_cos_mul_exp_neg_sq (Real.sqrt_pos.mpr hvτ) m
      calc (2 / Real.pi) * ((1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
            Real.cos (t * m) * Real.exp (-((Real.sqrt (v + τ ^ 2)) ^ 2 * t ^ 2) / 2))
          = (1 / Real.pi) * ∫ t in Ioi (0 : ℝ),
            Real.cos (t * m) * Real.exp (-((Real.sqrt (v + τ ^ 2)) ^ 2 * t ^ 2) / 2) := by ring
        _ = (1 / Real.sqrt (v + τ ^ 2)) * stdNormalPdf (m / Real.sqrt (v + τ ^ 2)) := hI
    rw [← heval]
    exact hdiff.2.const_mul (2 / Real.pi)
  -- Since `(A - B)' = 0` on `[0, 1]`, `A 1 - B 1 = A 0 - B 0`.
  have hAB : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => A u - B u) 0 v := fun v hv =>
    ((hA_deriv v hv).sub (hB_deriv v hv)).congr_deriv (by ring)
  have hcont : ContinuousOn (fun u => A u - B u) (Icc 0 1) :=
    fun v hv => (hAB v hv).continuousAt.continuousWithinAt
  have hdiff_on : DifferentiableOn ℝ (fun u => A u - B u) (interior (Icc 0 1)) := by
    rw [interior_Icc]
    exact fun v hv => (hAB v ⟨hv.1.le, hv.2.le⟩).differentiableAt.differentiableWithinAt
  have hle1 : A 0 - B 0 ≤ A 1 - B 1 := by
    have := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff_on (fun v hv => by
      rw [interior_Icc] at hv; rw [(hAB v ⟨hv.1.le, hv.2.le⟩).deriv])
    exact this ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hle2 : A 1 - B 1 ≤ A 0 - B 0 := by
    have := antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff_on (fun v hv => by
      rw [interior_Icc] at hv; rw [(hAB v ⟨hv.1.le, hv.2.le⟩).deriv])
    exact this ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hA0 : A 0 = symPosPartGauss m τ 0 := by
    simp only [A, zero_add, Real.sqrt_sq hτ.le]
    exact (symPosPartGauss_at_zero m hτ).symm
  have hA1 : A 1 = symPosPartGauss m (Real.sqrt (1 + τ ^ 2)) 0 := by
    simp only [A]
    exact (symPosPartGauss_at_zero m (Real.sqrt_pos.mpr (by positivity))).symm
  have hB0 : B 0 = 0 := by simp [B]
  have hB1 : B 1 = (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
      ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
    simp [B]
  linarith

/-- Gaussian expectation of `symPosPartGauss m τ`:
`E_Z[S(m, τ; Z)] = S(m, √(1 + τ²); 0)`. -/
theorem gaussExpect_symPosPartGauss (m : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    gaussExpect (symPosPartGauss m τ) = symPosPartGauss m (Real.sqrt (1 + τ ^ 2)) 0 := by
  have hrew : (fun z : ℝ => symPosPartGauss m τ z * stdNormalPdf z) =
      fun z => symPosPartGauss m τ 0 * stdNormalPdf z +
        (2 / Real.pi) * ((∫ t in Ioi (0 : ℝ),
          ((1 - Real.cos (t * z)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) *
          stdNormalPdf z) := by
    funext z; rw [symPosPartGauss_fourier m hτ z]; ring
  -- Product integrability on `ℝ × Ioi 0` for Fubini swap:
  let g : ℝ → ℝ → ℝ := fun z t =>
    ((1 - Real.cos (t * z)) / t ^ 2) * Real.cos (m * t) *
      Real.exp (-(τ ^ 2 * t ^ 2) / 2) * stdNormalPdf z
  have hb : 0 < τ ^ 2 / 2 := by positivity
  have h1_int : Integrable (fun z : ℝ => (z ^ 2 / 2) * stdNormalPdf z) volume :=
    ((integrable_pow_mul_stdNormalPdf 2).const_mul (1 / 2)).congr (Eventually.of_forall fun z => by ring)
  have h2_int : Integrable (fun t : ℝ => Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by congr 1; ring)).integrableOn
  have hg_prod : Integrable (Function.uncurry g) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ((p.1 ^ 2 / 2) * stdNormalPdf p.1) * Real.exp (-(τ ^ 2 * p.2 ^ 2) / 2))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      h1_int.mul_prod h2_int
    refine hdom.mono' (by unfold Function.uncurry; dsimp only [g]; fun_prop) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))), p.2 ∈ Ioi (0 : ℝ) := by
      have h1 : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ Ioi (0 : ℝ) :=
        ae_restrict_mem measurableSet_Ioi
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h1
    filter_upwards [hae] with p hp
    dsimp only [Function.uncurry, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (stdNormalPdf_pos p.1),
      show |p.2 ^ 2| = p.2 ^ 2 from abs_of_pos (sq_pos_of_pos hp)]
    have hcos1 : |1 - Real.cos (p.2 * p.1)| / p.2 ^ 2 ≤ p.1 ^ 2 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hp)]
      have := abs_one_sub_cos_le_sq_div_two (p.2 * p.1)
      linarith [show (p.2 * p.1) ^ 2 / 2 = p.1 ^ 2 / 2 * p.2 ^ 2 by ring]
    have hcos2 : |1 - Real.cos (p.2 * p.1)| / p.2 ^ 2 * |Real.cos (m * p.2)| ≤ p.1 ^ 2 / 2 :=
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hcos1
    have h3 := mul_le_mul_of_nonneg_right hcos2
      (mul_nonneg (Real.exp_pos (-(τ ^ 2 * p.2 ^ 2) / 2)).le (stdNormalPdf_nonneg p.1))
    linarith [show (p.1 ^ 2 / 2) * (Real.exp (-(τ ^ 2 * p.2 ^ 2) / 2) * stdNormalPdf p.1) =
      (p.1 ^ 2 / 2) * stdNormalPdf p.1 * Real.exp (-(τ ^ 2 * p.2 ^ 2) / 2) by ring]
  have hfub := MeasureTheory.integral_integral_swap hg_prod
  have hlhs_int : Integrable (fun z : ℝ =>
      (∫ t in Ioi (0 : ℝ), ((1 - Real.cos (t * z)) / t ^ 2) * Real.cos (m * t) *
        Real.exp (-(τ ^ 2 * t ^ 2) / 2)) * stdNormalPdf z) volume := by
    have h := hg_prod.integral_prod_left
    exact h.congr (Eventually.of_forall fun z => by dsimp [Function.uncurry, g]; rw [integral_mul_const])
  unfold gaussExpect
  rw [hrew, integral_add (integrable_stdNormalPdf.const_mul _) (hlhs_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_stdNormalPdf, mul_one]
  have hswap : ∫ z : ℝ, (∫ t in Ioi (0 : ℝ),
      ((1 - Real.cos (t * z)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) *
        stdNormalPdf z =
      ∫ t in Ioi (0 : ℝ),
        ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
    have hpull : ∀ z : ℝ, (∫ t in Ioi (0 : ℝ),
        ((1 - Real.cos (t * z)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) *
          stdNormalPdf z = ∫ t in Ioi (0 : ℝ), g z t := fun z => by
      dsimp [g]; rw [integral_mul_const]
    simp_rw [hpull]
    rw [hfub]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    dsimp [g]
    have hpull2 : (fun z : ℝ => ((1 - Real.cos (t * z)) / t ^ 2) * Real.cos (m * t) *
        Real.exp (-(τ ^ 2 * t ^ 2) / 2) * stdNormalPdf z) =
        fun z => (Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          ((1 - Real.cos (t * z)) * stdNormalPdf z) := funext fun z => by ring
    rw [hpull2, integral_const_mul]
    have hsub_z : ∫ z : ℝ, (1 - Real.cos (t * z)) * stdNormalPdf z = 1 - Real.exp (-(t ^ 2) / 2) := by
      have hcos_int : Integrable (fun z : ℝ => Real.cos (t * z) * stdNormalPdf z) := by
        refine integrable_stdNormalPdf.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
        exact mul_le_of_le_one_left (stdNormalPdf_nonneg z) (Real.abs_cos_le_one _)
      have hsp : (fun z : ℝ => (1 - Real.cos (t * z)) * stdNormalPdf z) =
          fun z => stdNormalPdf z - Real.cos (t * z) * stdNormalPdf z := funext fun z => by ring
      rw [hsp, integral_sub integrable_stdNormalPdf hcos_int, integral_stdNormalPdf]
      have hc := gaussExpect_cos t
      unfold gaussExpect at hc; rw [hc]
    rw [hsub_z]; ring
  rw [hswap, ← symPosPartGauss_sigma_fourier m hτ]

/-- **Master Rademacher–Gaussian Fourier Difference Identity:**
for any finite Rademacher sum `W = radSum u`, `m : ℝ`, and `τ > 0`,
`E[S(m, τ; W)] - S(m, √(1 + τ²); 0) = (2/π) ∫_{t>0} (cos(m t) exp(-τ² t² / 2) / t²) (exp(-t²/2) - ∏ cos(u_i t)) dt`. -/
theorem E_symPosPartGauss_sub_gauss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (m : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    E (fun x => symPosPartGauss m τ (radSum u x)) - symPosPartGauss m (Real.sqrt (1 + τ ^ 2)) 0 =
      (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        (Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) / t ^ 2) *
          (Real.exp (-(t ^ 2) / 2) - ∏ i, Real.cos (u i * t)) := by
  have h1 : E (fun x => symPosPartGauss m τ (radSum u x)) =
      symPosPartGauss m τ 0 + (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
    have hpt : (fun x : ι → Bool => symPosPartGauss m τ (radSum u x)) =
        fun x => symPosPartGauss m τ 0 +
          (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
            ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (m * t) *
              Real.exp (-(τ ^ 2 * t ^ 2) / 2) :=
      funext fun x => symPosPartGauss_fourier m hτ (radSum u x)
    rw [hpt, E_add, E_const, E_smul]
    congr 2
    unfold E
    rw [← integral_finsetSum Finset.univ (fun x _ => integrableOn_one_sub_cos_div_sq_mul_exp m hτ (radSum u x)),
      ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hpull : (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
        Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι =
        E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 *
          Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
      unfold E
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]
      ring
    rw [hpull]
    have hEsub : E (fun x => 1 - Real.cos (t * radSum u x)) = 1 - ∏ i, Real.cos (u i * t) := by
      have hrew : (fun x : ι → Bool => 1 - Real.cos (t * radSum u x)) =
          fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
      rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
      have hcomm : ∏ i, Real.cos (t * u i) = ∏ i, Real.cos (u i * t) :=
        Finset.prod_congr rfl fun i _ => by rw [mul_comm]
      rw [hcomm]; ring
    rw [hEsub]
  have hint_prod : IntegrableOn (fun t : ℝ =>
      ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume := by
    have hsum : IntegrableOn (fun t : ℝ =>
        (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) * Real.cos (m * t) *
          Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι) (Ioi (0 : ℝ)) volume :=
      (integrable_finsetSum Finset.univ fun x _ =>
        integrableOn_one_sub_cos_div_sq_mul_exp m hτ (radSum u x)).div_const _
    refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only
    have hpull : (∑ x : ι → Bool, ((1 - Real.cos (t * radSum u x)) / t ^ 2) *
        Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) / 2 ^ Fintype.card ι =
        E (fun x => 1 - Real.cos (t * radSum u x)) / t ^ 2 *
          Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2) := by
      unfold E; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div]; ring
    rw [hpull]
    have hrew : (fun x : ι → Bool => 1 - Real.cos (t * radSum u x)) =
        fun x => (1 : ℝ) + (-1 : ℝ) * Real.cos (t * radSum u x) := funext fun x => by ring
    rw [hrew, E_add, E_const, E_smul, E_cos_radSum]
    have hcomm : ∏ i, Real.cos (t * u i) = ∏ i, Real.cos (u i * t) :=
      Finset.prod_congr rfl fun i _ => by rw [mul_comm]
    rw [hcomm]; ring
  have hint_exp : IntegrableOn (fun t : ℝ =>
      ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume := by
    have hb : 0 < τ ^ 2 / 2 := by positivity
    have hexp : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-(τ ^ 2 * t ^ 2) / 2))
        (Ioi (0 : ℝ)) volume :=
      (((integrable_exp_neg_mul_sq hb).congr (Eventually.of_forall fun t => by congr 1; ring)).const_mul
        (1 / 2)).integrableOn
    refine hexp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      show |t ^ 2| = t ^ 2 from abs_of_pos (sq_pos_of_pos ht)]
    have hle1 : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hge : 1 - t ^ 2 / 2 ≤ Real.exp (-(t ^ 2) / 2) := by
      have := Real.add_one_le_exp (-(t ^ 2) / 2); linarith
    have h1 : |1 - Real.exp (-(t ^ 2) / 2)| / t ^ 2 ≤ 1 / 2 := by
      rw [abs_of_nonneg (by linarith), div_le_iff₀ (sq_pos_of_pos ht)]; linarith
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1)
      (Real.exp_pos _).le
  rw [h1, symPosPartGauss_sigma_fourier m hτ]
  have hdiff : symPosPartGauss m τ 0 + (2 / Real.pi) *
      (∫ t in Ioi (0 : ℝ), ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) * Real.cos (m * t) *
        Real.exp (-(τ ^ 2 * t ^ 2) / 2)) -
      (symPosPartGauss m τ 0 + (2 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) * Real.cos (m * t) *
          Real.exp (-(τ ^ 2 * t ^ 2) / 2)) =
      (2 / Real.pi) * ((∫ t in Ioi (0 : ℝ), ((1 - ∏ i, Real.cos (u i * t)) / t ^ 2) *
        Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) -
        ∫ t in Ioi (0 : ℝ), ((1 - Real.exp (-(t ^ 2) / 2)) / t ^ 2) *
          Real.cos (m * t) * Real.exp (-(τ ^ 2 * t ^ 2) / 2)) := by ring
  rw [hdiff, ← integral_sub hint_prod hint_exp]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring

/-! ## 4. Gaussian Tail `I_exp`, Exact Antiderivative `M1`, and Even Gaussian Moments -/

/-- Gaussian tail integral `I_exp(T, α) = (2 / π) ∫_T^∞ e^{-α t²/2} / t² dt`. -/
noncomputable def I_exp (T α : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 2

lemma integrableOn_exp_div_sq {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => Real.exp (-(α * t ^ 2) / 2) / t ^ 2) (Ioi T) volume := by
  have hexp : IntegrableOn (fun t : ℝ => (1 / T ^ 2) * Real.exp (-(α * t ^ 2) / 2))
      (Ioi T) volume :=
    (((integrable_exp_neg_mul_sq (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by congr 1; ring)).const_mul (1 / T ^ 2)).integrableOn
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(α * t ^ 2) / 2) / t ^ 2)
      (volume.restrict (Ioi T)) :=
    (ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
      (fun t ht => (sq_pos_of_pos (hT.trans ht)).ne')).aestronglyMeasurable measurableSet_Ioi
  refine hexp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have htT : T < t := ht
  have ht0 : 0 < t := hT.trans htT
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos ht0)]
  have hsq : T ^ 2 ≤ t ^ 2 := by nlinarith [htT.le]
  calc Real.exp (-(α * t ^ 2) / 2) / t ^ 2
      ≤ Real.exp (-(α * t ^ 2) / 2) / T ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hT) hsq
    _ = (1 / T ^ 2) * Real.exp (-(α * t ^ 2) / 2) := by ring

/-- Exact closed form of `I_exp(T, α)` in terms of `exp` and `erfcReal` (Theorem 4.1, eq. (1530)):
`I_exp(T, α) = (2/π) (e^{-α T²/2} / T - √(π α / 2) erfc(√(α/2) T))`. -/
theorem I_exp_eq {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    I_exp T α = (2 / Real.pi) *
      (Real.exp (-(α * T ^ 2) / 2) / T -
        Real.sqrt (Real.pi * α / 2) * erfcReal (Real.sqrt (α / 2) * T)) := by
  unfold I_exp
  congr 1
  let F : ℝ → ℝ := fun t =>
    -Real.exp (-(α * t ^ 2) / 2) / t - Real.sqrt (Real.pi * α / 2) * erfReal (Real.sqrt (α / 2) * t)
  have hF' : ∀ t ∈ Ici T, HasDerivAt F (Real.exp (-(α * t ^ 2) / 2) / t ^ 2) t := by
    intro t ht
    have htpos : 0 < t := hT.trans_le ht
    have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
      exact this.congr_deriv (by simp; ring)
    have hexp := ((Real.hasDerivAt_exp (-(α * t ^ 2) / 2)).comp t harg).neg
    have h1 := hexp.div (hasDerivAt_id t) htpos.ne'
    have h2 := ((hasDerivAt_erfReal (Real.sqrt (α / 2) * t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt (α / 2)))).const_mul (Real.sqrt (Real.pi * α / 2))
    refine (h1.sub h2).congr_deriv ?_
    have hsq1 : (Real.sqrt (α / 2) * t) ^ 2 = α * t ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
    have hsq2 : Real.sqrt (Real.pi * α / 2) * (2 / Real.sqrt Real.pi) * Real.sqrt (α / 2) = α := by
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hrew : Real.pi * α / 2 = Real.pi * (α / 2) := by ring
      rw [hrew, Real.sqrt_mul Real.pi_pos.le (α / 2)]
      field_simp [hspi]
      rw [Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
    rw [hsq1, show -(α * t ^ 2 / 2) = -(α * t ^ 2) / 2 by ring]
    have hsub : Real.sqrt (Real.pi * α / 2) *
        (2 / Real.sqrt Real.pi * Real.exp (-(α * t ^ 2) / 2) * (Real.sqrt (α / 2) * 1)) =
        α * Real.exp (-(α * t ^ 2) / 2) := by
      calc Real.sqrt (Real.pi * α / 2) *
            (2 / Real.sqrt Real.pi * Real.exp (-(α * t ^ 2) / 2) * (Real.sqrt (α / 2) * 1))
          = (Real.sqrt (Real.pi * α / 2) * (2 / Real.sqrt Real.pi) * Real.sqrt (α / 2)) *
              Real.exp (-(α * t ^ 2) / 2) := by ring
        _ = α * Real.exp (-(α * t ^ 2) / 2) := by rw [hsq2]
    rw [hsub]
    simp only [Function.comp_apply, Pi.neg_apply, id_eq]
    field_simp [htpos.ne']; ring
  have htend : Tendsto F atTop (𝓝 (-Real.sqrt (Real.pi * α / 2))) := by
    have ht1 : Tendsto (fun t : ℝ => -Real.exp (-(α * t ^ 2) / 2) / t) atTop (𝓝 0) := by
      have he : Tendsto (fun t : ℝ => Real.exp (-(α * t ^ 2) / 2)) atTop (𝓝 0) := by
        have h0 := tendsto_pow_mul_exp_neg_mul_sq_atTop 0 (b := α / 2) (by positivity)
        exact h0.congr fun t => by simp [show -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 by ring]
      have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hmul := (he.neg.mul hinv)
      simp only [neg_zero, mul_zero] at hmul
      exact hmul.congr fun t => by ring
    have ht2 : Tendsto (fun t : ℝ => Real.sqrt (Real.pi * α / 2) * erfReal (Real.sqrt (α / 2) * t))
        atTop (𝓝 (Real.sqrt (Real.pi * α / 2))) := by
      have hlin : Tendsto (fun t : ℝ => Real.sqrt (α / 2) * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity)) tendsto_id
      simpa using (tendsto_erfReal_atTop.comp hlin).const_mul (Real.sqrt (Real.pi * α / 2))
    have hsub := ht1.sub ht2
    rw [zero_sub] at hsub
    exact hsub
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hF' (integrableOn_exp_div_sq hT hα) htend
  rw [hint]
  dsimp [F]
  rw [erfReal_eq_one_sub_erfcReal]
  ring

lemma I_exp_nonneg {T α : ℝ} : 0 ≤ I_exp T α := by
  unfold I_exp
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => ?_)
  exact div_nonneg (Real.exp_pos _).le (sq_nonneg t)

lemma I_exp_antitone_left {T₁ T₂ α : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂) (hα : 0 < α) :
    I_exp T₂ α ≤ I_exp T₁ α := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set (integrableOn_exp_div_sq hT₁ hα)
    (ae_of_all _ fun t => div_nonneg (Real.exp_pos _).le (sq_nonneg t))
    (Eventually.of_forall (Ioi_subset_Ioi h12))

lemma I_exp_antitone_right {T α₁ α₂ : ℝ} (hT : 0 < T) (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) :
    I_exp T α₂ ≤ I_exp T α₁ := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_exp_div_sq hT (hα₁.trans_le h12))
    (integrableOn_exp_div_sq hT hα₁) measurableSet_Ioi fun t _ => ?_
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg t)
  nlinarith [sq_nonneg t]

lemma I_exp_sub_I_exp {t₁ t₂ α : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) (hα : 0 < α) :
    I_exp t₁ α - I_exp t₂ α =
      (2 / Real.pi) * ∫ t in Ioc t₁ t₂, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by
  unfold I_exp
  rw [← mul_sub]
  congr 1
  have hunion : Ioi t₁ = Ioc t₁ t₂ ∪ Ioi t₂ := (Ioc_union_Ioi_eq_Ioi h12).symm
  have hdisj : Disjoint (Ioc t₁ t₂) (Ioi t₂) := Ioc_disjoint_Ioi_same
  have hint := integrableOn_exp_div_sq ht₁ hα
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (Ioc_subset_Ioi_self)) (hint.mono_set (Ioi_subset_Ioi h12))]
  ring

/-- Exact antiderivative `M₁(α, t) = ∫₀ᵗ u² exp(-α u² / 2) du` (Theorem 4.3, eq. (1976)). -/
noncomputable def M1_antideriv (α t : ℝ) : ℝ :=
  (1 / α) * (Real.sqrt (Real.pi / (2 * α)) * erfReal (Real.sqrt (α / 2) * t) -
    t * Real.exp (-(α * t ^ 2) / 2))

lemma hasDerivAt_M1_antideriv {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (M1_antideriv α) (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) t := by
  unfold M1_antideriv
  have h1 := ((hasDerivAt_erfReal (Real.sqrt (α / 2) * t)).comp t
    ((hasDerivAt_id t).const_mul (Real.sqrt (α / 2)))).const_mul (Real.sqrt (Real.pi / (2 * α)))
  have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
    exact this.congr_deriv (by simp; ring)
  have h2 := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-(α * t ^ 2) / 2)).comp t harg)
  refine ((h1.sub h2).const_mul (1 / α)).congr_deriv ?_
  have hsq1 : (Real.sqrt (α / 2) * t) ^ 2 = α * t ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
  have hcoef : Real.sqrt (Real.pi / (2 * α)) * (2 / Real.sqrt Real.pi) * Real.sqrt (α / 2) = 1 := by
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_div hα.le]
    field_simp [hspi, hs2, hsα]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq1, show -(α * t ^ 2 / 2) = -(α * t ^ 2) / 2 by ring]
  have hterm : Real.sqrt (Real.pi / (2 * α)) *
      (2 / Real.sqrt Real.pi * Real.exp (-(α * t ^ 2) / 2) * (Real.sqrt (α / 2) * 1)) =
      Real.exp (-(α * t ^ 2) / 2) := by
    calc Real.sqrt (Real.pi / (2 * α)) *
          (2 / Real.sqrt Real.pi * Real.exp (-(α * t ^ 2) / 2) * (Real.sqrt (α / 2) * 1))
        = (Real.sqrt (Real.pi / (2 * α)) * (2 / Real.sqrt Real.pi) * Real.sqrt (α / 2)) *
            Real.exp (-(α * t ^ 2) / 2) := by ring
      _ = Real.exp (-(α * t ^ 2) / 2) := by rw [hcoef, one_mul]
  rw [hterm]
  simp only [Function.comp_apply, id_eq]
  field_simp [hα.ne']; ring

theorem integral_Ioc_sq_mul_exp_neg_sq {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫ t in Ioc a b, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      M1_antideriv α b - M1_antideriv α a := by
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_M1_antideriv hα t)
    (Continuous.intervalIntegrable (by fun_prop) a b)

/-- Exact half-line even Gaussian moments `∫_{t>0} t^{2k} exp(-α t²/2) dt` for `k = 1, 2, 3`,
used in Theorem 4.1 eq. (1546). -/
theorem integral_Ioi_sq_mul_exp_neg_sq {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      Real.sqrt (Real.pi / (2 * α)) / α := by
  have htend : Tendsto (M1_antideriv α) atTop (𝓝 (Real.sqrt (Real.pi / (2 * α)) / α)) := by
    unfold M1_antideriv
    have hlin : Tendsto (fun t : ℝ => Real.sqrt (α / 2) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity)) tendsto_id
    have ht1 : Tendsto (fun t : ℝ => Real.sqrt (Real.pi / (2 * α)) * erfReal (Real.sqrt (α / 2) * t))
        atTop (𝓝 (Real.sqrt (Real.pi / (2 * α)))) := by
      simpa using (tendsto_erfReal_atTop.comp hlin).const_mul (Real.sqrt (Real.pi / (2 * α)))
    have ht2 : Tendsto (fun t : ℝ => t * Real.exp (-(α * t ^ 2) / 2)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_mul_exp_neg_mul_sq_atTop 1 (b := α / 2) (by positivity)
      exact h0.congr fun t => by simp [show -(α / 2) * t ^ 2 = -(α * t ^ 2) / 2 by ring]
    have hsub := (ht1.sub ht2).const_mul (1 / α)
    simpa [div_eq_mul_inv, mul_comm] using hsub
  have hint : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(α * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by ring_nf)).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_M1_antideriv hα t) hint htend
  have h0 : M1_antideriv α 0 = 0 := by simp [M1_antideriv, erfReal, erfIntReal_zero]
  rw [h, h0, sub_zero]

theorem integral_Ioi_pow_step {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2) =
      ((k + 1 : ℝ) / α) * ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(α * t ^ 2) / 2) := by
  let F : ℝ → ℝ := fun t => -((t ^ (k + 1) / α) * Real.exp (-(α * t ^ 2) / 2))
  have hF' : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
      (t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2) -
        ((k + 1 : ℝ) / α) * (t ^ k * Real.exp (-(α * t ^ 2) / 2))) t := by
    intro t _
    have hp : HasDerivAt (fun x : ℝ => x ^ (k + 1) / α) (((k + 1 : ℕ) : ℝ) * t ^ k / α) t := by
      simpa using (hasDerivAt_pow (k + 1) t).div_const α
    have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
      exact this.congr_deriv (by simp; ring)
    have hex := (Real.hasDerivAt_exp (-(α * t ^ 2) / 2)).comp t harg
    refine (hp.mul hex).neg.congr_deriv ?_
    simp only [Function.comp_apply]
    push_cast
    field_simp [hα.ne']; ring
  have hint_k2 : IntegrableOn (fun t : ℝ => t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq (k + 2) (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by ring_nf)).integrableOn
  have hint_k : IntegrableOn (fun t : ℝ => ((k + 1 : ℝ) / α) * (t ^ k * Real.exp (-(α * t ^ 2) / 2)))
      (Ioi (0 : ℝ)) volume :=
    (((integrable_pow_mul_exp_neg_mul_sq k (b := α / 2) (by positivity)).congr
      (Eventually.of_forall fun t => by ring_nf)).const_mul _).integrableOn
  have htend : Tendsto F atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_neg_mul_sq_atTop (k + 1) (b := α / 2) (by positivity)
    have hrew : F = fun t => -(1 / α) * (t ^ (k + 1) * Real.exp (-(α / 2) * t ^ 2)) := by
      funext t; dsimp [F]; ring_nf
    rw [hrew]; simpa using h0.const_mul (-(1 / α))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hF' (hint_k2.sub hint_k) htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_sub hint_k2 hint_k, integral_const_mul] at h
  linarith

theorem integral_Ioi_pow4_mul_exp_neg_sq {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-(α * t ^ 2) / 2) =
      3 * Real.sqrt (Real.pi / (2 * α)) / α ^ 2 := by
  have h := integral_Ioi_pow_step hα 2
  rw [integral_Ioi_sq_mul_exp_neg_sq hα] at h
  norm_num at h; rw [h]; ring

theorem integral_Ioi_pow6_mul_exp_neg_sq {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), t ^ 6 * Real.exp (-(α * t ^ 2) / 2) =
      15 * Real.sqrt (Real.pi / (2 * α)) / α ^ 3 := by
  have h := integral_Ioi_pow_step hα 4
  rw [integral_Ioi_pow4_mul_exp_neg_sq hα] at h
  norm_num at h; rw [h]; ring

end YuQ9.Fourier


