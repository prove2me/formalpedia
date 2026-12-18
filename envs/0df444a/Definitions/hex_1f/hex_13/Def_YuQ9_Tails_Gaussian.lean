-- Prove2me | Definitions.hex_1f.hex_13.Def_YuQ9_Tails_Gaussian
-- name    : YuQ9_Tails_Gaussian
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:16:12.018512+00:00
-- url     : https://prove2.me/theorems/1f13b6a9-ba75-5964-ae11-6b9342cff655
-- title:
--   YuQ9.Tails.Gaussian: verbatim lift of upstream YuQ9/Tails/Gaussian.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Tails/Gaussian.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 61 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 553-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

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
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.Gaussian`: Shared Standard-Normal Integrals, `erf`/`erfc`/`Φ`/`φ`, and Hubbard–Stratonovich

Self-contained Gaussian analysis infrastructure shared by `YuQ9.Tails.{EP3,Weven,LowBeta}`:

1. Standard normal density `stdNormalPdf` (`φ`), error functions `erf`, `erfc`, and CDF/tail
   `stdNormalCdf` (`Φ`), `stdNormalTail` (`Φ(-·)`) — definitionally identical to
   `YuHalf.Cert.{erfReal,erfcReal,PhiReal,PhiNegReal}`.
2. Polynomial-times-Gaussian integrability (`integrable_pow_mul_exp_neg_mul_sq`), limits,
   and exact moments `E[1] = 1`, `E[e^{-a Z²}] = (1 + 2 a)^{-1/2}`,
   `E[Z⁴ e^{-a Z²}] = 3 (1 + 2 a)^{-5/2}`, and `P(|Z| > M) = 2 Φ(-M) = erfc(M / √2)`.
3. 1D Gaussian Fourier transform `E[cos(y Z)] = e^{-y²/2}` and the **Hubbard–Stratonovich
   identity** for Rademacher sums:
   `E[exp(-g Y²)] = ∫ z, (∏ i, cos(√(2 g) a_i z)) φ(z) dz`.
4. **Fourier integral representation of `erf`**:
   `erf(γ y) = (2 / π) ∫_{w > 0} (sin(w y) / w) e^{-w²/(4 γ²)} dw`.
5. **2D Gaussian orthogonal invariance** (`gaussExpect_linear_comb`):
   `E_{Z, W}[f(p Z + q W)] = E_U[f(√(p² + q²) U)]` (via elementary Fubini + completing the square).
6. **Exact truncated cubic Gaussian moment** (`gaussExpect_posPart_cube`):
   `E[(u + Z)_+³] = (u³ + 3 u) Φ(u) + (u² + 2) φ(u)`.
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter Finset QStab QStab.HC
open scoped Topology

/-! ## 1. Standard Normal Density, Error Functions, and CDF -/

/-- Standard normal probability density `φ(x) = exp(-x²/2) / √(2 π)`. -/
noncomputable def stdNormalPdf (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Gaussian error integral `∫₀ˣ exp(-t²) dt`. -/
noncomputable def erfInt (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- Complementary error function `erfc(x) = 1 - (2 / √π) ∫₀ˣ exp(-t²) dt`. -/
noncomputable def erfc (x : ℝ) : ℝ :=
  1 - (2 / Real.sqrt Real.pi) * erfInt x

/-- Error function `erf(x) = (2 / √π) ∫₀ˣ exp(-t²) dt = 1 - erfc(x)`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * erfInt x

/-- Standard normal upper tail `Φ(-x) = (1 / 2) erfc(x / √2)`. -/
noncomputable def stdNormalTail (x : ℝ) : ℝ :=
  (1 / 2) * erfc (x / Real.sqrt 2)

/-- Standard normal CDF `Φ(x) = (1 / 2) erfc(-x / √2)`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  (1 / 2) * erfc (-x / Real.sqrt 2)

/-- Standard normal expectation `E_Z[f(Z)] = ∫ z, f(z) φ(z) dz`. -/
noncomputable def gaussExpect (f : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, f z * stdNormalPdf z

lemma stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x := by
  unfold stdNormalPdf
  have hpi : 0 < 2 * Real.pi := by positivity
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hpi)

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

lemma erfInt_zero : erfInt 0 = 0 := by simp [erfInt]
lemma erfc_zero : erfc 0 = 1 := by simp [erfc, erfInt_zero]
lemma erf_zero : erf 0 = 0 := by simp [erf, erfInt_zero]
lemma erf_eq_one_sub_erfc (x : ℝ) : erf x = 1 - erfc x := by unfold erf erfc; ring

lemma hasDerivAt_erfInt (x : ℝ) : HasDerivAt erfInt (Real.exp (-(x ^ 2))) x := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

lemma hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x :=
  (hasDerivAt_erfInt x).const_mul (2 / Real.sqrt Real.pi)

lemma hasDerivAt_erfc (x : ℝ) :
    HasDerivAt erfc (-(2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x := by
  unfold erfc
  exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_erf x)).congr_deriv (by ring)

lemma hasDerivAt_stdNormalCdf (x : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf x) x := by
  unfold stdNormalCdf stdNormalPdf
  have h1 : HasDerivAt (fun t : ℝ => -t / Real.sqrt 2) (-(1 / Real.sqrt 2)) x := by
    simpa using ((hasDerivAt_id x).neg.div_const (Real.sqrt 2)).congr_deriv (by ring)
  have h2 := ((hasDerivAt_erfc (-x / Real.sqrt 2)).comp x h1).const_mul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : (-x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hsq2, hsqrt]
  field_simp [hs2, hspi]

lemma hasDerivAt_stdNormalTail (x : ℝ) : HasDerivAt stdNormalTail (-stdNormalPdf x) x := by
  unfold stdNormalTail stdNormalPdf
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) x :=
    ((hasDerivAt_id x).div_const (Real.sqrt 2)).congr_deriv (by ring)
  have h2 := ((hasDerivAt_erfc (x / Real.sqrt 2)).comp x h1).const_mul (1 / 2 : ℝ)
  refine h2.congr_deriv ?_
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : (x / Real.sqrt 2) ^ 2 = x ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hsq2, hsqrt]
  field_simp [hs2, hspi]

lemma continuous_erf : Continuous erf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erf x).continuousAt

lemma continuous_erfc : Continuous erfc :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erfc x).continuousAt

lemma continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stdNormalCdf x).continuousAt

lemma erfInt_neg (x : ℝ) : erfInt (-x) = -erfInt x := by
  let g : ℝ → ℝ := fun t => erfInt (-t) + erfInt t
  have hg' : ∀ t, HasDerivAt g 0 t := fun t => by
    have h1 := (hasDerivAt_erfInt (-t)).comp t (hasDerivAt_id t).neg
    exact (h1.add (hasDerivAt_erfInt t)).congr_deriv (by ring)
  have h0 : g x = g 0 := is_const_of_deriv_eq_zero (fun t => (hg' t).differentiableAt)
    (fun t => (hg' t).deriv) x 0
  simp only [g, neg_zero, erfInt_zero, add_zero] at h0
  linarith

lemma erf_neg (x : ℝ) : erf (-x) = -erf x := by unfold erf; rw [erfInt_neg]; ring
lemma erfc_neg (x : ℝ) : erfc (-x) = 2 - erfc x := by unfold erfc; rw [erfInt_neg]; ring
lemma stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by simp [stdNormalCdf, erfc_zero]
lemma stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by simp [stdNormalTail, erfc_zero]

lemma stdNormalTail_eq_cdf_neg (x : ℝ) : stdNormalTail x = stdNormalCdf (-x) := by
  unfold stdNormalTail stdNormalCdf; simp

lemma stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x := by
  unfold stdNormalCdf
  have : -(-x) / Real.sqrt 2 = -(-x / Real.sqrt 2) := by ring
  rw [this, erfc_neg]; ring

lemma stdNormalCdf_add_tail (x : ℝ) : stdNormalCdf x + stdNormalTail x = 1 := by
  rw [stdNormalTail_eq_cdf_neg, stdNormalCdf_neg]; ring

lemma monotone_stdNormalCdf : Monotone stdNormalCdf :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_stdNormalCdf x).differentiableAt)
    (fun x => by rw [(hasDerivAt_stdNormalCdf x).deriv]; exact stdNormalPdf_nonneg x)

lemma antitone_erfc : Antitone erfc :=
  antitone_of_deriv_nonpos (fun x => (hasDerivAt_erfc x).differentiableAt)
    (fun x => by
      rw [(hasDerivAt_erfc x).deriv]
      have hpos : 0 < (2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2)) := by
        have := Real.sqrt_pos.mpr Real.pi_pos; positivity
      linarith)

lemma tendsto_erfc_atTop : Tendsto erfc atTop (𝓝 0) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Ioi (0 : ℝ)) volume := by
    have h := (integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one).integrableOn (s := Ioi 0)
    exact h.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simp only [div_one] at h
    convert h using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring_nf
  have htend : Tendsto erfInt atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
    rw [← hval]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hmul := htend.const_mul (2 / Real.sqrt Real.pi)
  have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq]
  rw [h1] at hmul
  change Tendsto (fun x => 1 - (2 / Real.sqrt Real.pi) * erfInt x) atTop (𝓝 0)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul

lemma tendsto_stdNormalTail_atTop : Tendsto stdNormalTail atTop (𝓝 0) := by
  unfold stdNormalTail
  have hdiv : Tendsto (fun x : ℝ => x / Real.sqrt 2) atTop atTop :=
    Tendsto.atTop_div_const (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) tendsto_id
  simpa using (tendsto_erfc_atTop.comp hdiv).const_mul (1 / 2 : ℝ)

lemma tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) := by
  have h : stdNormalCdf = fun x => 1 - stdNormalTail x := funext fun x => by
    linarith [stdNormalCdf_add_tail x]
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_stdNormalTail_atTop

lemma tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) := by
  have h : stdNormalCdf = fun x => stdNormalTail (-x) := funext fun x => by
    rw [stdNormalTail_eq_cdf_neg, neg_neg]
  rw [h]
  exact tendsto_stdNormalTail_atTop.comp tendsto_neg_atBot_atTop

lemma erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ y in atTop, erfc y ≤ erfc x :=
    (eventually_ge_atTop x).mono fun _ hy => antitone_erfc hy
  linarith [le_of_tendsto tendsto_erfc_atTop hev]

lemma erfc_le_one {x : ℝ} (hx : 0 ≤ x) : erfc x ≤ 1 := by
  rw [← erfc_zero]; exact antitone_erfc hx

lemma stdNormalCdf_nonneg (x : ℝ) : 0 ≤ stdNormalCdf x :=
  mul_nonneg (by norm_num) (erfc_nonneg _)

lemma stdNormalCdf_le_one (x : ℝ) : stdNormalCdf x ≤ 1 := by
  have h : 0 ≤ stdNormalTail x := mul_nonneg (by norm_num) (erfc_nonneg _)
  linarith [stdNormalCdf_add_tail x]

lemma stdNormalCdf_le_half {x : ℝ} (hx : x ≤ 0) : stdNormalCdf x ≤ 1 / 2 := by
  rw [← stdNormalCdf_zero]; exact monotone_stdNormalCdf hx

/-! ## 2. Polynomial-Gaussian Integrability and Exact Moments -/

/-- Elementary domination `|z|^k * exp(-b z²) ≤ C * exp(-(b/2) z²)` for `b > 0`. -/
lemma abs_pow_mul_exp_neg_mul_sq_le (k : ℕ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    |z ^ k * Real.exp (-b * z ^ 2)| ≤
      (1 + (k.factorial : ℝ) * (2 / b) ^ k) * Real.exp (-(b / 2) * z ^ 2) := by
  have hpow : |z| ^ k ≤ 1 + (z ^ 2) ^ k := by
    rcases le_or_gt |z| 1 with h1 | h1
    · have : |z| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg z) h1
      linarith [pow_nonneg (sq_nonneg z) k]
    · have hsq : |z| ≤ z ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg z]
      have : |z| ^ k ≤ (z ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg z) hsq k
      linarith
  have hterm : ((b / 2) * z ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((b / 2) * z ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (b / 2) * z ^ 2) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hsingle := Finset.single_le_sum (f := fun i => ((b / 2) * z ^ 2) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    exact hsingle.trans hsum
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
  have hexp_split : Real.exp (-b * z ^ 2) = Real.exp (-(b / 2) * z ^ 2) * Real.exp (-((b / 2) * z ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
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
  have hsq : Tendsto (fun z : ℝ => -(b / 2) * z ^ 2) atTop atBot := by
    have h1 : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(b / 2) < 0) h1
  have hexp : Tendsto (fun z : ℝ => (1 + (k.factorial : ℝ) * (2 / b) ^ k) *
      Real.exp (-(b / 2) * z ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (1 + (k.factorial : ℝ) * (2 / b) ^ k)
  refine squeeze_zero_norm (fun z => ?_) hexp
  simpa [Real.norm_eq_abs] using abs_pow_mul_exp_neg_mul_sq_le k hb z

lemma integrable_stdNormalPdf : Integrable stdNormalPdf := by
  unfold stdNormalPdf
  have h := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).div_const (Real.sqrt (2 * Real.pi))
  exact h.congr (Eventually.of_forall fun z => by ring_nf)

lemma integrable_pow_mul_stdNormalPdf (k : ℕ) :
    Integrable (fun z : ℝ => z ^ k * stdNormalPdf z) := by
  have h := (integrable_pow_mul_exp_neg_mul_sq k (b := (1 / 2 : ℝ)) (by norm_num)).div_const
    (Real.sqrt (2 * Real.pi))
  exact h.congr (Eventually.of_forall fun z => by unfold stdNormalPdf; ring_nf)

/-- `∫ z, φ(z) dz = 1`. -/
theorem integral_stdNormalPdf : ∫ z : ℝ, stdNormalPdf z = 1 := by
  unfold stdNormalPdf
  rw [integral_div]
  have h : (fun z : ℝ => Real.exp (-(z ^ 2) / 2)) = fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2) :=
    funext fun z => by congr 1; ring
  rw [h, integral_gaussian]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

/-- `∫ z, exp(-a z²) φ(z) dz = 1 / √(1 + 2 a)` for `a ≥ 0`. -/
theorem integral_exp_neg_mul_sq_mul_stdNormalPdf {a : ℝ} (ha : 0 ≤ a) :
    ∫ z : ℝ, Real.exp (-(a * z ^ 2)) * stdNormalPdf z = 1 / Real.sqrt (1 + 2 * a) := by
  have hrew : (fun z : ℝ => Real.exp (-(a * z ^ 2)) * stdNormalPdf z) =
      fun z : ℝ => Real.exp (-((a + 1 / 2 : ℝ)) * z ^ 2) / Real.sqrt (2 * Real.pi) := by
    funext z; unfold stdNormalPdf
    rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
  rw [hrew, integral_div, integral_gaussian]
  have hpos : 0 < 1 + 2 * a := by linarith
  have hpi_eq : Real.pi / (a + 1 / 2) = (2 * Real.pi) / (1 + 2 * a) := by
    field_simp [hpos.ne']; ring
  rw [hpi_eq, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs2pi, (Real.sqrt_pos.mpr hpos).ne']

/-- `∫ z, z⁴ exp(-b z²) dz = 3 √(π / b) / (4 b²)` for `b > 0`. -/
theorem integral_pow4_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, z ^ 4 * Real.exp (-b * z ^ 2) = 3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2) := by
  let F : ℝ → ℝ := fun z => -(z ^ 3 / (2 * b) + 3 * z / (4 * b ^ 2)) * Real.exp (-b * z ^ 2)
  have hF' : ∀ z : ℝ, HasDerivAt F ((z ^ 4 - 3 / (4 * b ^ 2)) * Real.exp (-b * z ^ 2)) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 3 / (2 * b) + 3 * t / (4 * b ^ 2)))
        (-(3 * z ^ 2 / (2 * b) + 3 / (4 * b ^ 2))) z := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 3 / (2 * b)) (3 * z ^ 2 / (2 * b)) z := by
        simpa using (hasDerivAt_pow 3 z).div_const (2 * b)
      have hb' : HasDerivAt (fun t : ℝ => 3 * t / (4 * b ^ 2)) (3 / (4 * b ^ 2)) z := by
        simpa using ((hasDerivAt_id z).const_mul 3).div_const (4 * b ^ 2)
      exact (ha.add hb').neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        ((-2 * b * z) * Real.exp (-b * z ^ 2)) z := by
      have hsq : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * z) z := by
        have := (hasDerivAt_pow 2 z).const_mul (-b)
        exact this.congr_deriv (by simp; ring)
      exact ((Real.hasDerivAt_exp (-b * z ^ 2)).comp z hsq).congr_deriv (mul_comm _ _)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hb.ne']; ring
  have hF_int : Integrable F := by
    have h3 := (integrable_pow_mul_exp_neg_mul_sq 3 hb).const_mul (-(1 / (2 * b)))
    have h1 := (integrable_pow_mul_exp_neg_mul_sq 1 hb).const_mul (-(3 / (4 * b ^ 2)))
    exact (h3.add h1).congr (Eventually.of_forall fun z => by dsimp [F]; ring)
  have hF'_int : Integrable (fun z : ℝ => (z ^ 4 - 3 / (4 * b ^ 2)) * Real.exp (-b * z ^ 2)) := by
    have h4 := integrable_pow_mul_exp_neg_mul_sq 4 hb
    have h0 := (integrable_exp_neg_mul_sq hb).const_mul (3 / (4 * b ^ 2))
    exact (h4.sub h0).congr (Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hF' hF'_int hF_int
  have hsplit : (fun z : ℝ => (z ^ 4 - 3 / (4 * b ^ 2)) * Real.exp (-b * z ^ 2)) =
      fun z : ℝ => z ^ 4 * Real.exp (-b * z ^ 2) - (3 / (4 * b ^ 2)) * Real.exp (-b * z ^ 2) :=
    funext fun z => by ring
  rw [hsplit, integral_sub (integrable_pow_mul_exp_neg_mul_sq 4 hb)
    ((integrable_exp_neg_mul_sq hb).const_mul _), integral_const_mul, integral_gaussian] at hzero
  have hr : (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) = 3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2) := by
    ring
  linarith

/-- `∫ z, z⁴ exp(-a z²) φ(z) dz = 3 / ((1 + 2 a)² √(1 + 2 a))` for `a ≥ 0`. -/
theorem integral_pow4_exp_neg_mul_sq_mul_stdNormalPdf {a : ℝ} (ha : 0 ≤ a) :
    ∫ z : ℝ, z ^ 4 * Real.exp (-(a * z ^ 2)) * stdNormalPdf z =
      3 / ((1 + 2 * a) ^ 2 * Real.sqrt (1 + 2 * a)) := by
  have hb : 0 < a + 1 / 2 := by linarith
  have hpos : 0 < 1 + 2 * a := by linarith
  have hrew : (fun z : ℝ => z ^ 4 * Real.exp (-(a * z ^ 2)) * stdNormalPdf z) =
      fun z : ℝ => (z ^ 4 * Real.exp (-(a + 1 / 2) * z ^ 2)) / Real.sqrt (2 * Real.pi) := by
    funext z; unfold stdNormalPdf
    rw [mul_div_assoc', mul_assoc, ← Real.exp_add]; congr 3; ring
  rw [hrew, integral_div, integral_pow4_mul_exp_neg_mul_sq hb]
  have hpi_eq : Real.pi / (a + 1 / 2) = (2 * Real.pi) / (1 + 2 * a) := by
    field_simp [hpos.ne']; ring
  rw [hpi_eq, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs : Real.sqrt (1 + 2 * a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs2pi, hs, hpos.ne']
  ring

/-- Tail probability `∫_{z > M} φ(z) dz = Φ(-M)`. -/
theorem setIntegral_Ioi_stdNormalPdf (M : ℝ) :
    ∫ z in Ioi M, stdNormalPdf z = stdNormalTail M := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := M)
    (fun x _ => hasDerivAt_stdNormalCdf x) integrable_stdNormalPdf.integrableOn
    tendsto_stdNormalCdf_atTop
  linarith [stdNormalCdf_add_tail M]

/-- Two-sided tail probability `∫_{|z| > M} φ(z) dz = 2 Φ(-M) = erfc(M / √2)` for `M ≥ 0`. -/
theorem integral_indicator_abs_gt_stdNormalPdf {M : ℝ} (hM : 0 ≤ M) :
    ∫ z : ℝ, Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z =
      2 * stdNormalTail M := by
  have hset : {z : ℝ | M < |z|} = Iio (-M) ∪ Ioi M := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hmeas : MeasurableSet {z : ℝ | M < |z|} := by
    rw [hset]; exact measurableSet_Iio.union measurableSet_Ioi
  have hrew : (fun z : ℝ => Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) =
      Set.indicator {z : ℝ | M < |z|} stdNormalPdf := by
    funext z; by_cases hz : z ∈ {z : ℝ | M < |z|} <;> simp [hz]
  rw [hrew, integral_indicator hmeas, hset]
  have hdisj : Disjoint (Iio (-M)) (Ioi M) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_Iio, Set.mem_Ioi] at hz1 hz2; linarith
  rw [setIntegral_union hdisj measurableSet_Ioi integrable_stdNormalPdf.integrableOn
    integrable_stdNormalPdf.integrableOn]
  have hright : ∫ z in Ioi M, stdNormalPdf z = stdNormalTail M := setIntegral_Ioi_stdNormalPdf M
  have hleft : ∫ z in Iio (-M), stdNormalPdf z = stdNormalTail M := by
    have h1 := integral_Iic_of_hasDerivAt_of_tendsto' (a := -M)
      (fun x _ => hasDerivAt_stdNormalCdf x) integrable_stdNormalPdf.integrableOn
      tendsto_stdNormalCdf_atBot
    rw [← integral_Iic_eq_integral_Iio, h1, sub_zero, ← stdNormalTail_eq_cdf_neg]
  rw [hleft, hright]; ring

lemma two_mul_stdNormalTail (M : ℝ) : 2 * stdNormalTail M = erfc (M / Real.sqrt 2) := by
  unfold stdNormalTail; ring

/-! ## 3. 1D Gaussian Cosine Transform and Hubbard–Stratonovich for Rademacher Sums -/

/-- Standard normal characteristic function (real part):
`∫ z, cos(y z) φ(z) dz = exp(-y²/2)`. -/
theorem integral_cos_mul_stdNormalPdf (y : ℝ) :
    ∫ z : ℝ, Real.cos (y * z) * stdNormalPdf z = Real.exp (-(y ^ 2) / 2) := by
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
  have hmul : ∫ z : ℝ, Real.exp (y ^ 2 / 2) * Real.exp (-(z ^ 2) / 2) * Real.cos (y * z) =
      Real.exp (y ^ 2 / 2) * Real.sqrt (2 * Real.pi) * ∫ z : ℝ, Real.cos (y * z) * stdNormalPdf z := by
    rw [← integral_const_mul]
    congr 1; funext z; unfold stdNormalPdf
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs]
  rw [hmul] at hre_int
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_ne : Real.exp (y ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsolve : ∫ z : ℝ, Real.cos (y * z) * stdNormalPdf z = (Real.exp (y ^ 2 / 2))⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero hexp_ne hs)
    rw [← hre_int]
    field_simp [hexp_ne, hs]
  rw [hsolve, ← Real.exp_neg]
  congr 1; ring

/-- Characteristic function of a Rademacher sum: `E[cos(t · ∑ a_i x_i)] = ∏ cos(t a_i)`. -/
theorem E_cos_radSum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (t : ℝ) :
    E (fun x => Real.cos (t * radSum a x)) = ∏ i, Real.cos (t * a i) := by
  -- Prove simultaneously `E[cos(t Y + θ)] = cos(θ) ∏ cos(t a_i)` via `cube_induction`.
  suffices h : ∀ (α : Type _) [Fintype α] [DecidableEq α] (b : α → ℝ) (θ : ℝ),
      E (fun x => Real.cos (t * radSum b x + θ)) = Real.cos θ * ∏ i, Real.cos (t * b i) by
    simpa using h ι a 0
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
    rw [h1]
    congr 1
    exact Equiv.prod_comp e (fun j => Real.cos (t * b j))
  · intro α _ _ _ b θ
    let x₀ : α → Bool := fun i => IsEmpty.elim ‹IsEmpty α› i
    rw [E_of_isEmpty _ x₀]
    simp [radSum]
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

/-- **Hubbard–Stratonovich Identity** for Rademacher sums (`g ≥ 0`):
`E[exp(-g Y²)] = ∫ z, (∏ i, cos(√(2 g) a_i z)) φ(z) dz`. -/
theorem hubbard_stratonovich_radSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {g : ℝ} (hg : 0 ≤ g) :
    E (fun x => Real.exp (-(g * radSum a x ^ 2))) =
      ∫ z : ℝ, (∏ i, Real.cos (Real.sqrt (2 * g) * a i * z)) * stdNormalPdf z := by
  have hint_x : ∀ x : ι → Bool,
      Integrable (fun z : ℝ => Real.cos (Real.sqrt (2 * g) * radSum a x * z) * stdNormalPdf z) := by
    intro x
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
    exact mul_le_of_le_one_left (stdNormalPdf_nonneg z) (Real.abs_cos_le_one _)
  have hpt : ∀ x : ι → Bool,
      Real.exp (-(g * radSum a x ^ 2)) =
        ∫ z : ℝ, Real.cos (Real.sqrt (2 * g) * radSum a x * z) * stdNormalPdf z := by
    intro x
    rw [integral_cos_mul_stdNormalPdf]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  simp_rw [hpt]
  unfold E
  rw [← integral_finsetSum _ fun x _ => hint_x x, ← integral_div]
  congr 1; funext z
  have hfactor : (∑ x : ι → Bool, Real.cos (Real.sqrt (2 * g) * radSum a x * z) * stdNormalPdf z) /
      2 ^ Fintype.card ι =
      E (fun x => Real.cos ((Real.sqrt (2 * g) * z) * radSum a x)) * stdNormalPdf z := by
    unfold E
    rw [← Finset.sum_mul, mul_div_right_comm]
    congr 2; refine Finset.sum_congr rfl fun x _ => by congr 1; ring
  rw [hfactor, E_cos_radSum]
  congr 1; refine Finset.prod_congr rfl fun i _ => by congr 1; ring

/-! ## 4. Fourier Integral Representation of `erf` -/

/-- **Fourier Integral Identity for `erf`** (used in Section 5.6 `erf_lin`):
for `γ > 0` and `y : ℝ`,
`erf(γ y) = (2 / π) ∫_{w > 0} (sin(w y) / w) exp(-w² / (4 γ²)) dw`. -/
theorem erf_eq_fourier_integral {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    erf (γ * y) =
      (2 / Real.pi) * ∫ w in Ioi (0 : ℝ), (Real.sin (w * y) / w) * Real.exp (-(w ^ 2) / (4 * γ ^ 2)) := by
  let b : ℝ := 1 / (4 * γ ^ 2)
  have hb : 0 < b := by positivity
  let G : ℝ → ℝ := fun u =>
    (2 / Real.pi) * ∫ w in Ioi (0 : ℝ), (Real.sin (w * u) / w) * Real.exp (-b * w ^ 2)
  have hG0 : G 0 = 0 := by simp [G]
  have herf0 : erf (γ * 0) = 0 := by simp [erf_zero]
  -- Show `HasDerivAt G ((2 * γ / √π) * exp(-(γ * u)^2)) u` for all `u : ℝ`.
  have hG' : ∀ u : ℝ, HasDerivAt G ((2 * γ / Real.sqrt Real.pi) * Real.exp (-((γ * u) ^ 2))) u := by
    intro u
    let F : ℝ → ℝ → ℝ := fun x w => (Real.sin (w * x) / w) * Real.exp (-b * w ^ 2)
    let F' : ℝ → ℝ → ℝ := fun x w => Real.cos (w * x) * Real.exp (-b * w ^ 2)
    let bound : ℝ → ℝ := fun w => Real.exp (-b * w ^ 2)
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume :=
      (integrable_exp_neg_mul_sq hb).integrableOn
    have hF_int : IntegrableOn (F u) (Ioi (0 : ℝ)) volume := by
      refine ((integrable_exp_neg_mul_sq hb).const_mul |u|).integrableOn.mono'
        (by fun_prop) (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _)]
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hsin : |Real.sin (w * u)| ≤ |w * u| := Real.abs_sin_le_abs
        rw [abs_mul] at hsin
        have hdiv : |Real.sin (w * u)| / |w| ≤ |u| := by
          rw [div_le_iff₀ (abs_pos.mpr hw)]; linarith
        exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound)
      (s := univ) univ_mem
      (Eventually.of_forall fun x => by fun_prop)
      hF_int
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun w x _ => by
        dsimp [F', bound]
        simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
      hbound_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw x _ => by
        dsimp [F, F']
        have hw' : (w : ℝ) ≠ 0 := ne_of_gt hw
        have h1 : HasDerivAt (fun t : ℝ => Real.sin (w * t)) (Real.cos (w * x) * w) x := by
          have := (Real.hasDerivAt_sin (w * x)).comp x ((hasDerivAt_id x).const_mul w)
          exact this.congr_deriv (by ring)
        refine ((h1.div_const w).mul_const (Real.exp (-b * w ^ 2))).congr_deriv ?_
        field_simp [hw'])
    -- Evaluate `∫_{w > 0} cos(w u) exp(-b w²) dw = (1/2) ∫_ℝ cos(w u) exp(-b w²) dw`.
    have heven_int : ∫ w in Ioi (0 : ℝ), Real.cos (w * u) * Real.exp (-b * w ^ 2) =
        (1 / 2 : ℝ) * ∫ w : ℝ, Real.cos (w * u) * Real.exp (-b * w ^ 2) := by
      have hint_all : Integrable (fun w : ℝ => Real.cos (w * u) * Real.exp (-b * w ^ 2)) := by
        refine (integrable_exp_neg_mul_sq hb).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
      have hneg : ∫ w in Iic (0 : ℝ), Real.cos (w * u) * Real.exp (-b * w ^ 2) =
          ∫ w in Ioi (0 : ℝ), Real.cos (w * u) * Real.exp (-b * w ^ 2) := by
        have hcomp := integral_comp_neg_Ioi (0 : ℝ)
          (fun w : ℝ => Real.cos (w * u) * Real.exp (-b * w ^ 2))
        simp only [neg_zero] at hcomp
        rw [← hcomp]
        refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
        rw [neg_mul, Real.cos_neg, neg_sq]
      have htot : ∫ w : ℝ, Real.cos (w * u) * Real.exp (-b * w ^ 2) =
          (∫ w in Iic (0 : ℝ), Real.cos (w * u) * Real.exp (-b * w ^ 2)) +
          (∫ w in Ioi (0 : ℝ), Real.cos (w * u) * Real.exp (-b * w ^ 2)) := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
      linarith
    -- Change variable `w = √2 γ z` in `∫_ℝ cos(w u) exp(-b w²) dw`.
    have hfull : ∫ w : ℝ, Real.cos (w * u) * Real.exp (-b * w ^ 2) =
        2 * γ * Real.sqrt Real.pi * Real.exp (-((γ * u) ^ 2)) := by
      set c : ℝ := Real.sqrt 2 * γ
      have hc : 0 < c := by positivity
      have hsub := Measure.integral_comp_mul_left (g := fun w : ℝ => Real.cos (w * u) * Real.exp (-b * w ^ 2)) c
      rw [abs_inv, abs_of_pos hc, smul_eq_mul] at hsub
      have hrew : (fun z : ℝ => Real.cos (c * z * u) * Real.exp (-b * (c * z) ^ 2)) =
          fun z : ℝ => Real.sqrt (2 * Real.pi) * (Real.cos ((c * u) * z) * stdNormalPdf z) := by
        funext z
        unfold stdNormalPdf
        have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hbc : -b * (c * z) ^ 2 = -(z ^ 2) / 2 := by
          dsimp [b, c]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hγ.ne']; ring
        rw [hbc]
        field_simp [hs]
      rw [hrew, integral_const_mul, integral_cos_mul_stdNormalPdf] at hsub
      have hcu : -((c * u) ^ 2) / 2 = -((γ * u) ^ 2) := by
        dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hcu] at hsub
      have hmul := congrArg (fun t => c * t) hsub
      rw [← mul_assoc c c⁻¹, mul_inv_cancel₀ hc.ne', one_mul] at hmul
      rw [← hmul]
      dsimp [c]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * γ * (Real.sqrt 2 * Real.sqrt Real.pi * Real.exp (-((γ * u) ^ 2)))
          = (Real.sqrt 2 * Real.sqrt 2) * γ * Real.sqrt Real.pi * Real.exp (-((γ * u) ^ 2)) := by ring
        _ = 2 * γ * Real.sqrt Real.pi * Real.exp (-((γ * u) ^ 2)) := by rw [hs2]
    have hG_deriv := hderiv.2.const_mul (2 / Real.pi)
    refine hG_deriv.congr_deriv ?_
    dsimp [F']
    rw [heven_int, hfull]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne', hspi]
    nlinarith [hsqpi]
  have herf' : ∀ u : ℝ, HasDerivAt (fun x => erf (γ * x))
      ((2 * γ / Real.sqrt Real.pi) * Real.exp (-((γ * u) ^ 2))) u := fun u => by
    have h := (hasDerivAt_erf (γ * u)).comp u ((hasDerivAt_id u).const_mul γ)
    exact h.congr_deriv (by ring)
  have hdiff_zero : ∀ u : ℝ, HasDerivAt (fun x => erf (γ * x) - G x) 0 u := fun u =>
    ((herf' u).sub (hG' u)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun u => (hdiff_zero u).differentiableAt)
    (fun u => (hdiff_zero u).deriv) y 0
  rw [herf0, hG0, sub_self] at hconst
  have hG_eq : G y = (2 / Real.pi) * ∫ w in Ioi (0 : ℝ), (Real.sin (w * y) / w) * Real.exp (-(w ^ 2) / (4 * γ ^ 2)) := by
    dsimp [G, b]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by congr 2; ring
  linarith

/-! ## 5. 2D Gaussian Rotation / Linear Combination Identity -/

/-- **2D Gaussian Rotation Identity:**
For any continuous `f : ℝ → ℝ` with quartic growth `|f x| ≤ C (1 + x⁴)` and any `p, q : ℝ`:
`∫ z, (∫ w, f (p z + q w) φ(w)) φ(z) = ∫ u, f (√(p² + q²) u) φ(u)`. -/
theorem gaussExpect_linear_comb {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hf_grow : ∀ x : ℝ, |f x| ≤ C * (1 + x ^ 4)) (p q : ℝ) :
    ∫ z : ℝ, (∫ w : ℝ, f (p * z + q * w) * stdNormalPdf w) * stdNormalPdf z =
      ∫ u : ℝ, f (Real.sqrt (p ^ 2 + q ^ 2) * u) * stdNormalPdf u := by
  -- Helper: `f (α x + β) * stdNormalPdf x` is integrable.
  have hint_lin : ∀ α β : ℝ, Integrable (fun x : ℝ => f (α * x + β) * stdNormalPdf x) := by
    intro α β
    have hdom : Integrable (fun x : ℝ =>
        C * (1 + 8 * α ^ 4 * x ^ 4 + 8 * β ^ 4) * stdNormalPdf x) := by
      have h0 := integrable_stdNormalPdf.const_mul (C * (1 + 8 * β ^ 4))
      have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul (C * (8 * α ^ 4))
      exact (h0.add h4).congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos x)]
    apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg x)
    refine (hf_grow (α * x + β)).trans ?_
    have h4 : (α * x + β) ^ 4 ≤ 8 * α ^ 4 * x ^ 4 + 8 * β ^ 4 := by
      have h1 : (α * x + β) ^ 2 ≤ 2 * (α * x) ^ 2 + 2 * β ^ 2 := by nlinarith [sq_nonneg (α * x - β)]
      have h2 : (α * x + β) ^ 4 = ((α * x + β) ^ 2) ^ 2 := by ring
      have h3 : ((α * x) ^ 2 - β ^ 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_nonneg (α * x + β)]
    nlinarith
  -- Case `p = 0`: `p z + q w = q w`, integrate out `z` directly.
  by_cases hp : p = 0
  · subst hp
    simp only [zero_mul, zero_add, zero_pow (by norm_num : 2 ≠ 0), Real.sqrt_sq_eq_abs]
    rw [integral_const_mul, integral_stdNormalPdf, mul_one]
    rcases le_or_gt 0 q with hq | hq
    · rw [abs_of_nonneg hq]
    · rw [abs_of_neg hq]
      have hneg := integral_neg_eq_self (fun u : ℝ => f (-q * u) * stdNormalPdf u) volume
      rw [← hneg]
      congr 1; funext w; rw [stdNormalPdf_neg]; congr 2; ring
  -- Case `p ≠ 0`: Fubini + 1D affine substitution `z = (s - q w) / p` + complete the square in `w`.
  set r : ℝ := Real.sqrt (p ^ 2 + q ^ 2)
  have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hp_pos : 0 < |p| := abs_pos.mpr hp
  -- Step 1: Joint integrability on `ℝ × ℝ` for Fubini.
  have hprod_int : Integrable (fun pair : ℝ × ℝ =>
      f (p * pair.1 + q * pair.2) * stdNormalPdf pair.2 * stdNormalPdf pair.1) := by
    have hdom_prod : Integrable (fun pair : ℝ × ℝ =>
        (C * (1 + 8 * p ^ 4 * pair.1 ^ 4) * stdNormalPdf pair.1) * stdNormalPdf pair.2 +
        (C * (8 * q ^ 4) * stdNormalPdf pair.1) * (pair.2 ^ 4 * stdNormalPdf pair.2)) := by
      have h1 : Integrable (fun x : ℝ => C * (1 + 8 * p ^ 4 * x ^ 4) * stdNormalPdf x) := by
        have ha := integrable_stdNormalPdf.const_mul C
        have hb := (integrable_pow_mul_stdNormalPdf 4).const_mul (C * (8 * p ^ 4))
        exact (ha.add hb).congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
      exact (h1.mul_prod integrable_stdNormalPdf).add
        ((integrable_stdNormalPdf.const_mul (C * (8 * q ^ 4))).mul_prod
          (integrable_pow_mul_stdNormalPdf 4))
    refine hdom_prod.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun pair => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdNormalPdf_pos pair.1),
      abs_of_pos (stdNormalPdf_pos pair.2)]
    have h4 : (p * pair.1 + q * pair.2) ^ 4 ≤ 8 * p ^ 4 * pair.1 ^ 4 + 8 * q ^ 4 * pair.2 ^ 4 := by
      have h1 : (p * pair.1 + q * pair.2) ^ 2 ≤ 2 * (p * pair.1) ^ 2 + 2 * (q * pair.2) ^ 2 := by
        nlinarith [sq_nonneg (p * pair.1 - q * pair.2)]
      have h2 : (p * pair.1 + q * pair.2) ^ 4 = ((p * pair.1 + q * pair.2) ^ 2) ^ 2 := by ring
      have h3 : ((p * pair.1) ^ 2 - (q * pair.2) ^ 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_nonneg (p * pair.1 + q * pair.2)]
    have hbound : |f (p * pair.1 + q * pair.2)| ≤
        C * (1 + 8 * p ^ 4 * pair.1 ^ 4 + 8 * q ^ 4 * pair.2 ^ 4) :=
      (hf_grow _).trans (by nlinarith)
    have hp1 := stdNormalPdf_nonneg pair.1
    have hp2 := stdNormalPdf_nonneg pair.2
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hp2) hp1
    linarith
  -- Step 2: Swap integrals via Fubini, then substitute `s = p z + q w` in the `z`-integral.
  have hswap : ∫ z : ℝ, (∫ w : ℝ, f (p * z + q * w) * stdNormalPdf w) * stdNormalPdf z =
      ∫ w : ℝ, (∫ z : ℝ, f (p * z + q * w) * stdNormalPdf z) * stdNormalPdf w := by
    have h1 : (fun z : ℝ => (∫ w : ℝ, f (p * z + q * w) * stdNormalPdf w) * stdNormalPdf z) =
        fun z => ∫ w : ℝ, f (p * z + q * w) * stdNormalPdf w * stdNormalPdf z := by
      funext z; rw [integral_mul_const]
    have h2 : (fun w : ℝ => (∫ z : ℝ, f (p * z + q * w) * stdNormalPdf z) * stdNormalPdf w) =
        fun w => ∫ z : ℝ, f (p * z + q * w) * stdNormalPdf w * stdNormalPdf z := by
      funext w; rw [← integral_mul_const]
      congr 1; funext z; ring
    rw [h1, h2]
    exact integral_integral_swap hprod_int
  rw [hswap]
  -- Step 3: For each `w`, change variable `z ↦ (s - q w) / p` in the inner integral.
  have hinner_sub : ∀ w : ℝ,
      ∫ z : ℝ, f (p * z + q * w) * stdNormalPdf z =
        |p|⁻¹ * ∫ s : ℝ, f s * stdNormalPdf ((s - q * w) / p) := by
    intro w
    have h1 := Measure.integral_comp_mul_left (g := fun t : ℝ => f (t + q * w) * stdNormalPdf (t / p)) p
    rw [abs_inv, smul_eq_mul] at h1
    have h2 := integral_add_right_eq_self (μ := volume) (fun s : ℝ => f s * stdNormalPdf ((s - q * w) / p)) (q * w)
    have h3 : (fun t : ℝ => f (t + q * w) * stdNormalPdf ((t + q * w - q * w) / p)) =
        fun t : ℝ => f (t + q * w) * stdNormalPdf (t / p) := by funext t; ring_nf
    rw [h3] at h2
    have h4 : (fun z : ℝ => f (p * z + q * w) * stdNormalPdf (p * z / p)) =
        fun z : ℝ => f (p * z + q * w) * stdNormalPdf z := by
      funext z; rw [mul_div_cancel_left₀ z hp]
    rw [h4] at h1
    rw [h1, h2]
  simp_rw [hinner_sub]
  -- Step 4: Complete the square: `φ((s - q w)/p) φ(w) = ...`
  have hsq_id : ∀ s w : ℝ,
      stdNormalPdf ((s - q * w) / p) * stdNormalPdf w =
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2) / (2 * r ^ 2)) *
        ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(r ^ 2 / (2 * p ^ 2)) * (w - q * s / r ^ 2) ^ 2)) := by
    intro s w
    unfold stdNormalPdf
    have hquad : -(((s - q * w) / p) ^ 2) / 2 + -(w ^ 2) / 2 =
        -(s ^ 2) / (2 * r ^ 2) + -(r ^ 2 / (2 * p ^ 2)) * (w - q * s / r ^ 2) ^ 2 := by
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
      have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      field_simp [hp2, hr2_ne]
      have hpoly : r ^ 4 = r ^ 2 * (p ^ 2 + q ^ 2) := by rw [← hr2]; ring
      rw [hr2]; ring
    calc Real.exp (-(((s - q * w) / p) ^ 2) / 2) / Real.sqrt (2 * Real.pi) *
          (Real.exp (-(w ^ 2) / 2) / Real.sqrt (2 * Real.pi))
        = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) *
            (Real.exp (-(((s - q * w) / p) ^ 2) / 2) * Real.exp (-(w ^ 2) / 2)) := by ring
      _ = (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(((s - q * w) / p) ^ 2) / 2 + -(w ^ 2) / 2) := by rw [← Real.exp_add]
      _ = _ := by rw [hquad, Real.exp_add]; ring
  -- Joint integrability of `(w, s) ↦ f s * φ((s - q w)/p) * φ(w)` for second Fubini.
  have hprod_int2 : Integrable (fun pair : ℝ × ℝ =>
      f pair.2 * stdNormalPdf ((pair.2 - q * pair.1) / p) * stdNormalPdf pair.1) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))]
    constructor
    · refine Eventually.of_forall fun w => ?_
      have hsub_int : Integrable (fun s : ℝ => f s * stdNormalPdf ((s - q * w) / p)) := by
        have h1 := (hint_lin p (q * w)).comp_div hp
        have h2 := h1.comp_sub_right (q * w)
        exact h2.congr (Eventually.of_forall fun s => by
          dsimp only; rw [mul_div_cancel₀ _ hp, sub_add_cancel])
      exact hsub_int.mul_const (stdNormalPdf w)
    · have houter : Integrable (fun w : ℝ =>
          |p| * ∫ z : ℝ, C * (1 + 8 * p ^ 4 * z ^ 4 + 8 * q ^ 4 * w ^ 4) *
            stdNormalPdf z * stdNormalPdf w) := by
        have heval : ∀ w : ℝ,
            ∫ z : ℝ, C * (1 + 8 * p ^ 4 * z ^ 4 + 8 * q ^ 4 * w ^ 4) * stdNormalPdf z * stdNormalPdf w =
              (C * (1 + 8 * q ^ 4 * w ^ 4) * (∫ z, stdNormalPdf z) +
               C * (8 * p ^ 4) * (∫ z, z ^ 4 * stdNormalPdf z)) * stdNormalPdf w := by
          intro w
          rw [integral_mul_const]
          congr 1
          have hrew : (fun z : ℝ => C * (1 + 8 * p ^ 4 * z ^ 4 + 8 * q ^ 4 * w ^ 4) * stdNormalPdf z) =
              fun z => (C * (1 + 8 * q ^ 4 * w ^ 4)) * stdNormalPdf z +
                       (C * (8 * p ^ 4)) * (z ^ 4 * stdNormalPdf z) := funext fun z => by ring
          rw [hrew, integral_add (integrable_stdNormalPdf.const_mul _)
            ((integrable_pow_mul_stdNormalPdf 4).const_mul _), integral_const_mul, integral_const_mul]
        simp_rw [heval]
        have h0 := integrable_stdNormalPdf.const_mul
          (|p| * (C * (∫ z, stdNormalPdf z) + C * (8 * p ^ 4) * (∫ z, z ^ 4 * stdNormalPdf z)))
        have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul
          (|p| * (C * (8 * q ^ 4) * (∫ z, stdNormalPdf z)))
        exact (h0.add h4).congr (Eventually.of_forall fun w => by dsimp only [Pi.add_apply]; ring)
      refine houter.mono' ?_ (Eventually.of_forall fun w => ?_)
      · exact (Continuous.aestronglyMeasurable
          (f := fun pair : ℝ × ℝ => f pair.2 * stdNormalPdf ((pair.2 - q * pair.1) / p) * stdNormalPdf pair.1)
          (by fun_prop)).norm.integral_prod_right'
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hsub_norm : ∫ s : ℝ, ‖f s * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w‖ =
            |p| * ∫ z : ℝ, |f (p * z + q * w)| * stdNormalPdf z * stdNormalPdf w := by
          have h1 := Measure.integral_comp_mul_left
            (g := fun t : ℝ => |f (t + q * w)| * stdNormalPdf (t / p) * stdNormalPdf w) p
          rw [abs_inv, smul_eq_mul] at h1
          have h2 := integral_add_right_eq_self (μ := volume)
            (fun s : ℝ => |f s| * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w) (q * w)
          have h3 : (fun t : ℝ => |f (t + q * w)| * stdNormalPdf ((t + q * w - q * w) / p) * stdNormalPdf w) =
              fun t : ℝ => |f (t + q * w)| * stdNormalPdf (t / p) * stdNormalPdf w := by
            funext t; ring_nf
          rw [h3] at h2
          have h4 : (fun z : ℝ => |f (p * z + q * w)| * stdNormalPdf (p * z / p) * stdNormalPdf w) =
              fun z : ℝ => |f (p * z + q * w)| * stdNormalPdf z * stdNormalPdf w := by
            funext z; rw [mul_div_cancel_left₀ z hp]
          rw [h4] at h1
          have h5 : (fun s : ℝ => ‖f s * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w‖) =
              fun s => |f s| * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w := by
            funext s
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdNormalPdf_pos _),
              abs_of_pos (stdNormalPdf_pos _)]
          rw [h5, ← h2, h1, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
        rw [hsub_norm]
        apply mul_le_mul_of_nonneg_left _ hp_pos.le
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun z => mul_nonneg (mul_nonneg (abs_nonneg _) (stdNormalPdf_nonneg z)) (stdNormalPdf_nonneg w))
          ?_ (Eventually.of_forall fun z => ?_)
        · have h0 := integrable_stdNormalPdf.const_mul (C * (1 + 8 * q ^ 4 * w ^ 4) * stdNormalPdf w)
          have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul (C * (8 * p ^ 4) * stdNormalPdf w)
          exact (h0.add h4).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
        · have h4 : (p * z + q * w) ^ 4 ≤ 8 * p ^ 4 * z ^ 4 + 8 * q ^ 4 * w ^ 4 := by
            have h1 : (p * z + q * w) ^ 2 ≤ 2 * (p * z) ^ 2 + 2 * (q * w) ^ 2 := by
              nlinarith [sq_nonneg (p * z - q * w)]
            have h2 : (p * z + q * w) ^ 4 = ((p * z + q * w) ^ 2) ^ 2 := by ring
            have h3 : ((p * z) ^ 2 - (q * w) ^ 2) ^ 2 ≥ 0 := sq_nonneg _
            nlinarith [sq_nonneg (p * z + q * w)]
          have hb : |f (p * z + q * w)| ≤ C * (1 + 8 * p ^ 4 * z ^ 4 + 8 * q ^ 4 * w ^ 4) :=
            (hf_grow (p * z + q * w)).trans (by nlinarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (stdNormalPdf_nonneg z))
            (stdNormalPdf_nonneg w)
  -- Step 5: Swap `w` and `s`, then integrate out `w`!
  have hswap2 : ∫ w : ℝ, (|p|⁻¹ * ∫ s : ℝ, f s * stdNormalPdf ((s - q * w) / p)) * stdNormalPdf w =
      |p|⁻¹ * ∫ s : ℝ, ∫ w : ℝ, f s * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w := by
    have h1 : (fun w : ℝ => (|p|⁻¹ * ∫ s : ℝ, f s * stdNormalPdf ((s - q * w) / p)) * stdNormalPdf w) =
        fun w => |p|⁻¹ * ∫ s : ℝ, f s * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w := by
      funext w; rw [mul_assoc, integral_mul_const]
    rw [h1, integral_const_mul, integral_integral_swap hprod_int2]
  rw [hswap2]
  have hw_eval : ∀ s : ℝ,
      ∫ w : ℝ, f s * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w =
        (|p| / r) * (f s * (Real.exp (-(s ^ 2) / (2 * r ^ 2)) / Real.sqrt (2 * Real.pi))) := by
    intro s
    have hrew : (fun w : ℝ => f s * stdNormalPdf ((s - q * w) / p) * stdNormalPdf w) =
        fun w => (f s * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2) / (2 * r ^ 2)) *
            (1 / Real.sqrt (2 * Real.pi))) *
          Real.exp (-(r ^ 2 / (2 * p ^ 2)) * (w - q * s / r ^ 2) ^ 2) := by
      funext w; rw [mul_assoc, hsq_id]; ring
    rw [hrew, integral_const_mul, integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ => Real.exp (-(r ^ 2 / (2 * p ^ 2)) * x ^ 2)) (q * s / r ^ 2), integral_gaussian]
    have hsqrt_eq : Real.sqrt (Real.pi / (r ^ 2 / (2 * p ^ 2))) =
        Real.sqrt (2 * Real.pi) * |p| / r := by
      have harg : Real.pi / (r ^ 2 / (2 * p ^ 2)) = (2 * Real.pi) * (p ^ 2) / (r ^ 2) := by
        field_simp [hp, hr_pos.ne']
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le]
    rw [hsqrt_eq]
    have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs2pi, hr_pos.ne']
  simp_rw [hw_eval]
  rw [integral_const_mul, ← mul_assoc]
  have hcancel : |p|⁻¹ * (|p| / r) = r⁻¹ := by field_simp [hp_pos.ne', hr_pos.ne']
  rw [hcancel]
  -- Finally substitute `s = r * u`!
  have hfinal := Measure.integral_comp_mul_left
    (g := fun s : ℝ => f s * (Real.exp (-(s ^ 2) / (2 * r ^ 2)) / Real.sqrt (2 * Real.pi))) r
  rw [abs_inv, abs_of_pos hr_pos, smul_eq_mul] at hfinal
  rw [← hfinal]
  congr 1; funext u
  unfold stdNormalPdf
  have hru : -((r * u) ^ 2) / (2 * r ^ 2) = -(u ^ 2) / 2 := by
    rw [mul_pow]; field_simp [hr_pos.ne']
  rw [hru]

/-! ## 6. Exact Truncated Cubic Gaussian Moment (for `EP3`) -/

/-- Exact closed form for the truncated cubic standard-normal moment:
`∫ z, (max (u + z) 0)³ φ(z) dz = (u³ + 3 u) Φ(u) + (u² + 2) φ(u)`. -/
theorem gaussExpect_posPart_cube (u : ℝ) :
    ∫ z : ℝ, (max (u + z) 0) ^ 3 * stdNormalPdf z =
      (u ^ 3 + 3 * u) * stdNormalCdf u + (u ^ 2 + 2) * stdNormalPdf u := by
  have hint : Integrable (fun z : ℝ => (max (u + z) 0) ^ 3 * stdNormalPdf z) := by
    have hdom : Integrable (fun z : ℝ => (8 * |u| ^ 3 + 8 * (1 + z ^ 4)) * stdNormalPdf z) := by
      have h0 := integrable_stdNormalPdf.const_mul (8 * |u| ^ 3 + 8)
      have h4 := (integrable_pow_mul_stdNormalPdf 4).const_mul 8
      exact (h0.add h4).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
    apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
    have hmax : 0 ≤ max (u + z) 0 := le_max_right _ _
    rw [abs_of_nonneg (pow_nonneg hmax 3)]
    have hmle : max (u + z) 0 ≤ |u| + |z| :=
      max_le (le_trans (add_le_add (le_abs_self u) (le_abs_self z)) le_rfl) (by positivity)
    have hcube : (max (u + z) 0) ^ 3 ≤ (|u| + |z|) ^ 3 := pow_le_pow_left₀ hmax hmle 3
    have h3 : (|u| + |z|) ^ 3 ≤ 8 * |u| ^ 3 + 8 * |z| ^ 3 := by
      have ha : 0 ≤ |u| := abs_nonneg u
      have hb : 0 ≤ |z| := abs_nonneg z
      rcases le_total |u| |z| with h | h
      · have : (|u| + |z|) ^ 3 ≤ (2 * |z|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        nlinarith [pow_nonneg ha 3]
      · have : (|u| + |z|) ^ 3 ≤ (2 * |u|) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        nlinarith [pow_nonneg hb 3]
    have hz3 : |z| ^ 3 ≤ 1 + z ^ 4 := by
      rcases le_or_gt |z| 1 with h1 | h1
      · have : |z| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg z) h1
        have h4 : 0 ≤ z ^ 4 := by positivity
        linarith
      · have hle : |z| ^ 3 ≤ |z| ^ 4 := by
          calc |z| ^ 3 = |z| ^ 3 * 1 := (mul_one _).symm
            _ ≤ |z| ^ 3 * |z| := mul_le_mul_of_nonneg_left h1.le (by positivity)
            _ = |z| ^ 4 := by ring
        have h4 : |z| ^ 4 = z ^ 4 := by
          calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
            _ = (z ^ 2) ^ 2 := by rw [sq_abs]
            _ = z ^ 4 := by ring
        linarith
    linarith
  -- Split `ℝ = Iic (-u) ∪ Ioi (-u)`. On `Iic (-u)` the integrand is `0`.
  have hsplit : ∫ z : ℝ, (max (u + z) 0) ^ 3 * stdNormalPdf z =
      (∫ z in Iic (-u), (max (u + z) 0) ^ 3 * stdNormalPdf z) +
      (∫ z in Ioi (-u), (max (u + z) 0) ^ 3 * stdNormalPdf z) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hzero : ∫ z in Iic (-u), (max (u + z) 0) ^ 3 * stdNormalPdf z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    simp only [Set.mem_Iic] at hz
    rw [max_eq_right (by linarith)]; ring
  have hpos : ∫ z in Ioi (-u), (max (u + z) 0) ^ 3 * stdNormalPdf z =
      ∫ z in Ioi (-u), (u + z) ^ 3 * stdNormalPdf z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [Set.mem_Ioi] at hz
    rw [max_eq_left (by linarith)]
  rw [hsplit, hzero, zero_add, hpos]
  -- Exact antiderivative `H(z) = -((z² + 3 u z + 3 u² + 2) φ(z)) + (u³ + 3 u) Φ(z)`.
  let H : ℝ → ℝ := fun z =>
    -(z ^ 2 + 3 * u * z + 3 * u ^ 2 + 2) * stdNormalPdf z + (u ^ 3 + 3 * u) * stdNormalCdf z
  have hH' : ∀ z ∈ Ici (-u), HasDerivAt H ((u + z) ^ 3 * stdNormalPdf z) z := by
    intro z _
    have hp : HasDerivAt (fun t : ℝ => -(t ^ 2 + 3 * u * t + 3 * u ^ 2 + 2)) (-(2 * z + 3 * u)) z := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have h2 : HasDerivAt (fun t : ℝ => 3 * u * t) (3 * u) z := by
        simpa using (hasDerivAt_id z).const_mul (3 * u)
      exact (((h1.add h2).add (hasDerivAt_const z (3 * u ^ 2))).add (hasDerivAt_const z 2)).neg.congr_deriv
        (by ring)
    have hprod := hp.mul (hasDerivAt_stdNormalPdf z)
    have hcdf := (hasDerivAt_stdNormalCdf z).const_mul (u ^ 3 + 3 * u)
    exact (hprod.add hcdf).congr_deriv (by ring)
  have hH_top : Tendsto H atTop (𝓝 (u ^ 3 + 3 * u)) := by
    have hpoly_zero : Tendsto (fun z : ℝ => -(z ^ 2 + 3 * u * z + 3 * u ^ 2 + 2) * stdNormalPdf z)
        atTop (𝓝 0) := by
      have ht2 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 2 (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
        (-(1 / Real.sqrt (2 * Real.pi)))
      have ht1 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 1 (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
        (-(3 * u / Real.sqrt (2 * Real.pi)))
      have ht0 := (tendsto_pow_mul_exp_neg_mul_sq_atTop 0 (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
        (-((3 * u ^ 2 + 2) / Real.sqrt (2 * Real.pi)))
      have hsum := (ht2.add ht1).add ht0
      simp only [mul_zero, add_zero] at hsum
      refine hsum.congr fun z => ?_
      unfold stdNormalPdf
      have harg : -(1 / 2 : ℝ) * z ^ 2 = -(z ^ 2) / 2 := by ring
      rw [harg]; ring
    have hcdf_top : Tendsto (fun z : ℝ => (u ^ 3 + 3 * u) * stdNormalCdf z) atTop (𝓝 (u ^ 3 + 3 * u)) := by
      simpa using tendsto_stdNormalCdf_atTop.const_mul (u ^ 3 + 3 * u)
    change Tendsto (fun z => -(z ^ 2 + 3 * u * z + 3 * u ^ 2 + 2) * stdNormalPdf z +
        (u ^ 3 + 3 * u) * stdNormalCdf z) atTop (𝓝 (u ^ 3 + 3 * u))
    simpa using hpoly_zero.add hcdf_top
  have hint_pos : IntegrableOn (fun z : ℝ => (u + z) ^ 3 * stdNormalPdf z) (Ioi (-u)) volume := by
    refine hint.integrableOn.congr_fun (fun z hz => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hz
    dsimp only; rw [max_eq_left (by linarith)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH' hint_pos hH_top
  rw [hftc]
  dsimp [H]
  rw [stdNormalPdf_neg, stdNormalCdf_neg]
  ring

end YuQ9.Tails


