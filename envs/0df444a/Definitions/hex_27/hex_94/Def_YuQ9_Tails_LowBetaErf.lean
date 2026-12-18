-- Prove2me | Definitions.hex_27.hex_94.Def_YuQ9_Tails_LowBetaErf
-- name    : YuQ9_Tails_LowBetaErf
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:48:01.521286+00:00
-- url     : https://prove2.me/theorems/279467a5-c252-5e60-8399-873e7455ce94
-- title:
--   YuQ9.Tails.LowBetaErf: verbatim lift of upstream YuQ9/Tails/LowBetaErf.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Tails/LowBetaErf.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 20 public constants, 6 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1321-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_1f.hex_13.Def_YuQ9_Tails_Gaussian
import Definitions.hex_39.hex_16.Def_YuQ9_Tails_LowBetaAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.LowBetaErf`: Discretization, Panel Cover, and Tail Bounds for `erf_lin`

Helper module for `YuQ9.Tails.LowBeta` containing the definitions and proofs for:
- Matched scale `gammaSq`, `betaStar`, and all `erf_lin` error terms
  (`erfShiftPlain`, `erfShiftRefined`, `erfShiftBound`, `erfTailBound`,
   `erfPanelTerm`, `erfDiscBound`).
- Contiguous panel partition predicate `IsPanelCover` and additive integral decomposition.
- Fourier representation `T_erf_sub_erf_eq_integral` of `T_r[erf(β₀ Y)] - erf(β_{r,v} Y)`.
- High-frequency tail bound `erf_tail_norm_le`.
- Panel discretization bound `erf_disc_norm_le` (Proposition 5.6(2)(ii)).
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter QStab QStab.HC
open scoped Topology

/-! ## 1. Definitions for `erf_lin` -/

/-- Matched Gaussian scale squared `γ²(β₀, r, v) = β₀² r² / (1 + 2 β₀² (1 - r²) v)`. -/
noncomputable def gammaSq (β₀ r v : ℝ) : ℝ :=
  (β₀ ^ 2 * r ^ 2) / (1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v)

/-- Geometric-mean matched `erf` scale `β_* = (γ_min² γ_max²)^{1/4}`. -/
noncomputable def betaStar (β₀ r_lo r_hi V_lo V_hi : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (gammaSq β₀ r_lo V_hi * gammaSq β₀ r_hi V_lo))

/-- Plain Frullani shift error `ln(γ_max² / γ_min²) / (2 π)`. -/
noncomputable def erfShiftPlain (β₀ r_lo r_hi V_lo V_hi : ℝ) : ℝ :=
  Real.log (gammaSq β₀ r_hi V_lo / gammaSq β₀ r_lo V_hi) / (2 * Real.pi)

/-- Refined Frullani shift error using `‖sin(w Y)‖₂ ≤ 1/√2` on `w ≤ Ω_s = π / (4 α)`. -/
noncomputable def erfShiftRefined (β₀ r_lo r_hi V_lo V_hi α : ℝ) : ℝ :=
  let g_min2 := gammaSq β₀ r_lo V_hi
  let g_max2 := gammaSq β₀ r_hi V_lo
  let Ω_s := Real.pi / (4 * α)
  let A0_om2 := Ω_s ^ 2 / (4 * g_max2)
  Real.log (g_max2 / g_min2) / (2 * Real.sqrt 2 * Real.pi) +
    (1 - 1 / Real.sqrt 2) * (Real.exp (-A0_om2) / (Real.pi * A0_om2))

/-- Shift error `E_shift = min(erfShiftPlain, erfShiftRefined)`. -/
noncomputable def erfShiftBound (β₀ r_lo r_hi V_lo V_hi α : ℝ) : ℝ :=
  min (erfShiftPlain β₀ r_lo r_hi V_lo V_hi) (erfShiftRefined β₀ r_lo r_hi V_lo V_hi α)

/-- High-frequency tail error `E_tail = (8 β₀² / (π Ω_cut²)) exp(-Ω_cut² / (4 β₀²))`. -/
noncomputable def erfTailBound (β₀ Ω_cut : ℝ) : ℝ :=
  (8 * β₀ ^ 2 / (Real.pi * Ω_cut ^ 2)) * Real.exp (-(Ω_cut ^ 2) / (4 * β₀ ^ 2))

/-- Single panel contribution to `E_disc` on `[w_a, w_b]` (Proposition 5.6(2) & `exact_q9.py`). -/
noncomputable def erfPanelTerm (β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb : ℝ) : ℝ :=
  let S4_w := V_hi * α ^ 2 * wb ^ 3
  let x4 := (1 / 2) * cA4_max * S4_w * wb
  let EA := KA * V_hi * α ^ 4 * wb ^ 6
  let rad := Real.exp (-(ω_min * V_lo * wa ^ 2)) *
    (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
     Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
     2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
  let ratio := if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad
  Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) * (wb - wa) * ratio

/-- Total panel discretization error `E_disc = (2 / π) ∑_{[w_a, w_b]} erfPanelTerm ...`. -/
noncomputable def erfDiscBound (β₀ ω_min V_lo V_hi α cA4_max KA KB : ℝ)
    (panels : List (ℝ × ℝ)) : ℝ :=
  (2 / Real.pi) * (panels.map fun p => erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum

lemma gammaSq_pos {β₀ r v : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (hv : 0 ≤ v) :
    0 < gammaSq β₀ r v := by
  unfold gammaSq
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have hden : 0 < 1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v := by positivity
  positivity

lemma gammaSq_mono {β₀ r₁ r₂ v₁ v₂ : ℝ} (hβ₀ : 0 < β₀)
    (hr₁0 : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂1 : r₂ < 1) (hv₂0 : 0 ≤ v₂) (hv₂₁ : v₂ ≤ v₁) :
    gammaSq β₀ r₁ v₁ ≤ gammaSq β₀ r₂ v₂ := by
  unfold gammaSq
  have hv₁0 : 0 ≤ v₁ := hv₂0.trans hv₂₁
  have h1mr1 : 0 < 1 - r₁ ^ 2 := by nlinarith
  have h1mr2 : 0 < 1 - r₂ ^ 2 := by nlinarith
  have hden1 : 0 < 1 + 2 * β₀ ^ 2 * (1 - r₁ ^ 2) * v₁ := by positivity
  have hden2 : 0 < 1 + 2 * β₀ ^ 2 * (1 - r₂ ^ 2) * v₂ := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hr2 : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith) hr₁₂
  have hnum : β₀ ^ 2 * r₁ ^ 2 ≤ β₀ ^ 2 * r₂ ^ 2 := mul_le_mul_of_nonneg_left hr2 (sq_nonneg β₀)
  have hden_le : 1 + 2 * β₀ ^ 2 * (1 - r₂ ^ 2) * v₂ ≤ 1 + 2 * β₀ ^ 2 * (1 - r₁ ^ 2) * v₁ := by
    have h1 : (1 - r₂ ^ 2) * v₂ ≤ (1 - r₁ ^ 2) * v₁ := mul_le_mul (by linarith) hv₂₁ hv₂0 h1mr1.le
    nlinarith [sq_nonneg β₀]
  exact mul_le_mul hnum hden_le hden2.le (by positivity)

/-! ## 2. Elementary `L²`, Self-Adjointness, Exponential, and Panel-Cover Helpers -/

/-- Finite-cube `L²` triangle inequality: `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`. -/
lemma sqrt_E_add_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) :
    Real.sqrt (E (fun x => (f x + g x) ^ 2)) ≤
      Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2)) := by
  have hf_nn : 0 ≤ E (fun x => f x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have hg_nn : 0 ≤ E (fun x => g x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have hcs := E_mul_sq_le f g
  have hfg : E (fun x => f x * g x) ≤
      Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2)) := by
    have hsq : E (fun x => f x * g x) ^ 2 ≤
        (Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; exact hcs
    have hrhs_nn : 0 ≤ Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2)) := by positivity
    nlinarith
  have hexp : E (fun x => (f x + g x) ^ 2) =
      E (fun x => f x ^ 2) + 2 * E (fun x => f x * g x) + E (fun x => g x ^ 2) := by
    have hrew : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 :=
      funext fun x => by ring
    rw [hrew, E_add, E_add, E_smul]
  have hle : E (fun x => (f x + g x) ^ 2) ≤
      (Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2))) ^ 2 := by
    have hr : (Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2))) ^ 2 =
        E (fun x => f x ^ 2) + 2 * (Real.sqrt (E (fun x => f x ^ 2)) * Real.sqrt (E (fun x => g x ^ 2))) +
        E (fun x => g x ^ 2) := by
      rw [add_sq, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; ring
    linarith
  calc Real.sqrt (E (fun x => (f x + g x) ^ 2))
      ≤ Real.sqrt ((Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2))) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (E (fun x => f x ^ 2)) + Real.sqrt (E (fun x => g x ^ 2)) :=
        Real.sqrt_sq (by positivity)

/-- Self-adjointness of the noise operator `T r`: `E[T r f · g] = E[f · T r g]`. -/
lemma E_T_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (f g : (ι → Bool) → ℝ) :
    E (fun x => T r f x * g x) = E (fun x => f x * T r g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T]; ring

/-- Elementary exponential bound: `|e^x - 1| ≤ |x| e^{|x|}` for all `x : ℝ`. -/
private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
    have h1 := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx))]
    have h1 := Real.add_one_le_exp x
    have h2 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- Elementary one-sided exponential bound: if `0 ≤ K`, `x ≤ K`, and `x ≤ E_hi`,
then `e^x - 1 ≤ K * e^{E_hi}`. -/
private lemma exp_sub_one_le_of_le {x K E_hi : ℝ} (hK0 : 0 ≤ K) (hxK : x ≤ K) (hxE : x ≤ E_hi) :
    Real.exp x - 1 ≤ K * Real.exp E_hi := by
  rcases le_total x 0 with hx | hx
  · have h1 : Real.exp x - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx)
    have h2 : 0 ≤ K * Real.exp E_hi := mul_nonneg hK0 (Real.exp_pos E_hi).le
    linarith
  · have h1 := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hle : Real.exp x - 1 ≤ x * Real.exp x := by linarith
    have h2 : x * Real.exp x ≤ K * Real.exp E_hi :=
      mul_le_mul hxK (Real.exp_le_exp.mpr hxE) (Real.exp_pos x).le hK0
    exact hle.trans h2

/-- Contiguous panel partition predicate `IsPanelCover a b panels`:
`panels` is a finite list of adjacent intervals `[(a, w₁), (w₁, w₂), ..., (w_{k-1}, b)]`
partitioning `(a, b]`. -/
inductive IsPanelCover : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | nil (a : ℝ) : IsPanelCover a a []
  | cons {a b c : ℝ} {rest : List (ℝ × ℝ)} (hab : a ≤ b) (hrest : IsPanelCover b c rest) :
      IsPanelCover a c ((a, b) :: rest)

lemma IsPanelCover.le {a b : ℝ} {panels : List (ℝ × ℝ)} (h : IsPanelCover a b panels) : a ≤ b := by
  induction h with
  | nil _ => exact le_rfl
  | cons hab _ ih => exact hab.trans ih

lemma setIntegral_Ioc_panelCover {a b : ℝ} {panels : List (ℝ × ℝ)} {f : ℝ → ℝ}
    (hcov : IsPanelCover a b panels) (hf : IntegrableOn f (Ioc a b) volume) :
    ∫ w in Ioc a b, f w = (panels.map fun p => ∫ w in Ioc p.1 p.2, f w).sum := by
  induction hcov with
  | nil c => simp
  | @cons x y z rest hxy hrest ih =>
    have hyz : y ≤ z := hrest.le
    have hsplit : Ioc x z = Ioc x y ∪ Ioc y z := (Set.Ioc_union_Ioc_eq_Ioc hxy hyz).symm
    have hdisj : Disjoint (Ioc x y) (Ioc y z) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hf1 : IntegrableOn f (Ioc x y) volume := hf.mono_set (Set.Ioc_subset_Ioc_right hyz)
    have hf2 : IntegrableOn f (Ioc y z) volume := hf.mono_set (Set.Ioc_subset_Ioc_left hxy)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hf1 hf2, ih hf2]
    simp

/-! ## 3. Fourier Representation and Integrability of `T_r[erf(β₀ Y)] - erf(β_{r,v} Y)` -/

/-- Integrability of `(sin(w y) / w) * exp(-A w²)` on `(0, ∞)` for `A > 0`. -/
lemma integrableOn_sin_div_mul_exp {A : ℝ} (hA : 0 < A) (y : ℝ) :
    IntegrableOn (fun w : ℝ => (Real.sin (w * y) / w) * Real.exp (-A * w ^ 2)) (Ioi (0 : ℝ)) volume := by
  refine ((integrable_exp_neg_mul_sq hA).const_mul |y|).integrableOn.mono'
    (ContinuousOn.aestronglyMeasurable (fun w hw =>
      (((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw)).mul
        (Continuous.continuousAt (by fun_prop))).continuousWithinAt) measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
  have hw0 : 0 < w := hw
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hw0]
  have hsin : |Real.sin (w * y)| ≤ w * |y| := by
    calc |Real.sin (w * y)| ≤ |w * y| := Real.abs_sin_le_abs
      _ = w * |y| := by rw [abs_mul, abs_of_pos hw0]
  have hdiv : |Real.sin (w * y)| / w ≤ |y| := (div_le_iff₀ hw0).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

/-- Integrability on `(0, ∞)` of the discretization integrand `G(w, x)`. -/
lemma integrableOn_erf_diff_integrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (x : ι → Bool) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    IntegrableOn (fun w : ℝ =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)))
      (Ioi (0 : ℝ)) volume := by
  intro Y v ω
  have hA0 : 0 < 1 / (4 * β₀ ^ 2) := by positivity
  have hint_A : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      T r (fun y => Real.sin (w * Y y)) x) (Ioi (0 : ℝ)) volume := by
    unfold T
    have hrew : (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        ∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)) =
        fun w => ∑ y : ι → Bool, ((∏ i, kfac r (x i) (y i)) * (2 / Real.pi)) *
          ((Real.sin (w * Y y) / w) * Real.exp (-(1 / (4 * β₀ ^ 2)) * w ^ 2)) := by
      funext w; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : -(1 / (4 * β₀ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * β₀ ^ 2) := by ring
      rw [harg]; ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun y _ => (integrableOn_sin_div_mul_exp hA0 (Y y)).const_mul _
  have hint_B : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      (Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))) (Ioi (0 : ℝ)) volume := by
    have hA_comb : 0 < 1 / (4 * β₀ ^ 2) + ω * v / 2 := by
      have hω : 0 < ω := by dsimp [ω]; nlinarith
      have hv : 0 ≤ v := pow_sum_two_nonneg a
      positivity
    refine IntegrableOn.congr_fun ((integrableOn_sin_div_mul_exp hA_comb (r * Y x)).const_mul (2 / Real.pi))
      (fun w _ => ?_) measurableSet_Ioi
    have harg : -(1 / (4 * β₀ ^ 2) + ω * v / 2) * w ^ 2 =
        -(w ^ 2) / (4 * β₀ ^ 2) + -(ω * v * w ^ 2 / 2) := by ring
    rw [harg, Real.exp_add, show w * (r * Y x) = r * w * Y x by ring]; ring
  exact IntegrableOn.congr_fun (hint_A.sub hint_B) (fun w _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi

/-- Exact Fourier integral representation of `T_r[erf(β₀ Y)] - erf(β_{r,v} Y)`. -/
lemma T_erf_sub_erf_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (x : ι → Bool) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let β_rv := Real.sqrt (gammaSq β₀ r v)
    T r (fun y => erf (β₀ * Y y)) x - erf (β_rv * Y x) =
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) := by
  intro Y v ω β_rv
  have hv_nn : 0 ≤ v := pow_sum_two_nonneg a
  have hgrv : 0 < gammaSq β₀ r v := gammaSq_pos hβ₀ hr0 hr1 hv_nn
  have hβrv : 0 < β_rv := Real.sqrt_pos.mpr hgrv
  have hA0 : 0 < 1 / (4 * β₀ ^ 2) := by positivity
  -- Part A: Move `T r` inside the Fourier integral of `erf(β₀ Y)`.
  have hT_int : T r (fun y => erf (β₀ * Y y)) x =
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        T r (fun y => Real.sin (w * Y y)) x := by
    unfold T
    have hterm : ∀ y : ι → Bool,
        (∏ i, kfac r (x i) (y i)) * erf (β₀ * Y y) =
          ∫ w in Ioi (0 : ℝ), (∏ i, kfac r (x i) (y i)) *
            ((2 / Real.pi) * (Real.sin (w * Y y) / w) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2))) := fun y => by
      rw [erf_eq_fourier_integral hβ₀, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by ring
    simp_rw [hterm]
    have hint_y : ∀ y : ι → Bool,
        IntegrableOn (fun w : ℝ => (∏ i, kfac r (x i) (y i)) *
          ((2 / Real.pi) * (Real.sin (w * Y y) / w) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2))))
          (Ioi (0 : ℝ)) volume := fun y => by
      refine IntegrableOn.congr_fun
        ((integrableOn_sin_div_mul_exp hA0 (Y y)).const_mul ((∏ i, kfac r (x i) (y i)) * (2 / Real.pi)))
        (fun w _ => ?_) measurableSet_Ioi
      have harg : -(1 / (4 * β₀ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * β₀ ^ 2) := by ring
      rw [harg]; ring
    rw [← integral_finsetSum Finset.univ fun y _ => hint_y y]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  -- Part B: Change of variable `u = r * w` in the Fourier integral of `erf(β_{r,v} Y)`.
  have herf_rv : erf (β_rv * Y x) =
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) := by
    rw [erf_eq_fourier_integral hβrv]
    have hcov := integral_comp_mul_left_Ioi'
      (fun u : ℝ => (Real.sin (u * Y x) / u) * Real.exp (-(u ^ 2) / (4 * β_rv ^ 2))) 0 hr0
    rw [mul_zero] at hcov
    rw [← hcov, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have hexp_arg : -((r * w) ^ 2) / (4 * β_rv ^ 2) = -(w ^ 2) / (4 * β₀ ^ 2) + -(ω * v * w ^ 2 / 2) := by
      have hsq : β_rv ^ 2 = gammaSq β₀ r v := Real.sq_sqrt hgrv.le
      rw [hsq]; unfold gammaSq; dsimp [ω]
      have hden : 1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v ≠ 0 := by
        have : 0 < 1 - r ^ 2 := by nlinarith
        positivity
      field_simp [hβ₀.ne', hr0.ne', hden]; ring
    rw [hexp_arg, Real.exp_add]
    field_simp [hr0.ne', hw0.ne']
  -- Combine via `integral_sub`.
  have hint_A : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      T r (fun y => Real.sin (w * Y y)) x) (Ioi (0 : ℝ)) volume := by
    unfold T
    have hrew : (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        ∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)) =
        fun w => ∑ y : ι → Bool, ((∏ i, kfac r (x i) (y i)) * (2 / Real.pi)) *
          ((Real.sin (w * Y y) / w) * Real.exp (-(1 / (4 * β₀ ^ 2)) * w ^ 2)) := by
      funext w; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have harg : -(1 / (4 * β₀ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * β₀ ^ 2) := by ring
      rw [harg]; ring
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun y _ => (integrableOn_sin_div_mul_exp hA0 (Y y)).const_mul _
  have hint_B : IntegrableOn (fun w : ℝ => (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      (Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))) (Ioi (0 : ℝ)) volume := by
    have hA_comb : 0 < 1 / (4 * β₀ ^ 2) + ω * v / 2 := by
      have : 0 < ω := by dsimp [ω]; nlinarith
      positivity
    refine IntegrableOn.congr_fun ((integrableOn_sin_div_mul_exp hA_comb (r * Y x)).const_mul (2 / Real.pi))
      (fun w _ => ?_) measurableSet_Ioi
    have harg' : -(1 / (4 * β₀ ^ 2) + ω * v / 2) * w ^ 2 =
        -(w ^ 2) / (4 * β₀ ^ 2) + -(ω * v * w ^ 2 / 2) := by ring
    rw [harg', Real.exp_add, show w * (r * Y x) = r * w * Y x by ring]; ring
  rw [hT_int, herf_rv, ← integral_sub hint_A hint_B]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by ring

/-- Pointwise bound `|T_r[sin(w Y)](x) - e^{-ω v w² / 2} sin(r w Y x)| ≤ 2`. -/
private lemma abs_D_sin_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (w : ℝ) (x : ι → Bool) :
    |T r (fun y => Real.sin (w * radSum a y)) x -
      Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)| ≤ 2 := by
  have h1 : |T r (fun y => Real.sin (w * radSum a y)) x| ≤ 1 :=
    abs_T_le_one (by rw [abs_of_pos hr0]; exact hr1.le) (fun y => Real.abs_sin_le_one _) x
  have h2 : |Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) ≤ 1 := by
      have hω : 0 < 1 - r ^ 2 := by nlinarith
      have hv : 0 ≤ pow_sum a 2 := pow_sum_two_nonneg a
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact mul_le_one₀ hexp (abs_nonneg _) (Real.abs_sin_le_one _)
  calc |T r (fun y => Real.sin (w * radSum a y)) x -
        Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)|
      ≤ |T r (fun y => Real.sin (w * radSum a y)) x| +
        |Real.exp (-((1 - r ^ 2) * pow_sum a 2 * w ^ 2 / 2)) * Real.sin (r * w * radSum a x)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- Helper: continuity of `w ↦ √(E[G(w)²])` on any set disjoint from `{0}`. -/
private lemma continuousOn_erf_diff_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (β₀ r : ℝ) {S : Set ℝ} (hS : ∀ w ∈ S, w ≠ 0) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    ContinuousOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) S := by
  intro Y v ω G
  have hcont_D : ∀ x : ι → Bool, Continuous (fun w : ℝ =>
      T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) := by
    intro x; unfold T; fun_prop
  have hcont_G : ∀ x : ι → Bool, ContinuousOn (fun w => G w x ^ 2) S := fun x w hw =>
    ((((continuousAt_const.mul ((Continuous.continuousAt (by fun_prop)).div continuousAt_id (hS w hw))).mul
      (hcont_D x).continuousAt).pow 2).continuousWithinAt)
  have hcont_E : ContinuousOn (fun w => E (fun x => G w x ^ 2)) S := by
    unfold E
    exact (continuousOn_finsetSum Finset.univ fun x _ => hcont_G x).div_const _
  exact Real.continuous_sqrt.comp_continuousOn hcont_E

/-! ## 4. High-Frequency Tail Bound `E_tail` -/

/-- **High-Frequency Tail Bound `E_tail` (Proposition 5.6(2)(ii)):**
`‖∫_{w > Ω_cut} (2/π) (e^{-w²/(4 β₀²)} / w) D_sin(w) dw‖₂ ≤ erfTailBound β₀ Ω_cut`. -/
theorem erf_tail_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r Ω_cut : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (hΩ : 0 < Ω_cut) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    Real.sqrt (E (fun x => (∫ w in Ioi Ω_cut, G w x) ^ 2)) ≤ erfTailBound β₀ Ω_cut := by
  intro Y v ω G
  set A : ℝ := 1 / (4 * β₀ ^ 2)
  have hA : 0 < A := by positivity
  have htail_base : IntegrableOn (fun w : ℝ => Real.exp (-A * w ^ 2) / w) (Ioi Ω_cut) volume := by
    refine ((integrable_exp_neg_mul_sq hA).const_mul (1 / Ω_cut)).integrableOn.mono'
      (ContinuousOn.aestronglyMeasurable (fun w hw =>
        ((Continuous.continuousAt (by fun_prop)).div continuousAt_id
          (ne_of_gt (lt_trans hΩ hw))).continuousWithinAt) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw_pos : 0 < w := lt_trans hΩ hw
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hw_pos), one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hΩ hw.out.le) (Real.exp_pos _).le
  have hG_abs : ∀ w : ℝ, Ω_cut < w → ∀ x : ι → Bool,
      |G w x| ≤ (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := by
    intro w hw x
    have hw_pos : 0 < w := lt_trans hΩ hw
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos hw_pos]
    have h2 := abs_D_sin_le_two a hr0 hr1 w x
    have harg : -(w ^ 2) / (4 * β₀ ^ 2) = -A * w ^ 2 := by dsimp [A]; ring
    rw [harg]
    calc (2 / Real.pi) * (Real.exp (-A * w ^ 2) / w) *
          |T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)|
        ≤ (2 / Real.pi) * (Real.exp (-A * w ^ 2) / w) * 2 := by gcongr
      _ = (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := by ring
  have hG_int : ∀ x : ι → Bool, IntegrableOn (fun w => G w x) (Ioi Ω_cut) volume := fun x =>
    (integrableOn_erf_diff_integrand a hβ₀ hr0 hr1 x).mono_set (Set.Ioi_subset_Ioi hΩ.le)
  have hnorm_le : ∀ w : ℝ, Ω_cut < w →
      Real.sqrt (E (fun x => G w x ^ 2)) ≤ (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := by
    intro w hw
    have hw_pos : 0 < w := lt_trans hΩ hw
    have hE_le : E (fun x => G w x ^ 2) ≤ ((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2 := by
      calc E (fun x => G w x ^ 2) ≤ E (fun _ : ι → Bool => ((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2) := by
            refine E_mono fun x => ?_
            rw [← sq_abs (G w x)]
            exact sq_le_sq' (by linarith [abs_nonneg (G w x), hG_abs w hw x]) (hG_abs w hw x)
        _ = ((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2 := E_const _
    calc Real.sqrt (E (fun x => G w x ^ 2))
        ≤ Real.sqrt (((4 / Real.pi) * (Real.exp (-A * w ^ 2) / w)) ^ 2) := Real.sqrt_le_sqrt hE_le
      _ = (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) := Real.sqrt_sq (by positivity)
  have hcont_N : ContinuousOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioi Ω_cut) :=
    continuousOn_erf_diff_norm a β₀ r fun w hw => ne_of_gt (lt_trans hΩ hw)
  have hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioi Ω_cut) volume :=
    (htail_base.const_mul (4 / Real.pi)).mono' (hcont_N.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hnorm_le w hw))
  calc Real.sqrt (E (fun x => (∫ w in Ioi Ω_cut, G w x) ^ 2))
      ≤ ∫ w in Ioi Ω_cut, Real.sqrt (E (fun x => G w x ^ 2)) := sqrt_E_integral_sq_le hG_int hN_int
    _ ≤ ∫ w in Ioi Ω_cut, (4 / Real.pi) * (Real.exp (-A * w ^ 2) / w) :=
        setIntegral_mono_on hN_int (htail_base.const_mul (4 / Real.pi)) measurableSet_Ioi hnorm_le
    _ = (4 / Real.pi) * ∫ w in Ioi Ω_cut, Real.exp (-A * w ^ 2) / w := integral_const_mul _ _
    _ ≤ (4 / Real.pi) * (Real.exp (-A * Ω_cut ^ 2) / (2 * A * Ω_cut ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_exp_neg_div_w_le hA hΩ) (by positivity)
    _ = erfTailBound β₀ Ω_cut := by
        unfold erfTailBound; dsimp [A]
        have harg : -(1 / (4 * β₀ ^ 2)) * Ω_cut ^ 2 = -(Ω_cut ^ 2) / (4 * β₀ ^ 2) := by ring
        rw [harg]; field_simp [Real.pi_pos.ne', hβ₀.ne', hΩ.ne']; ring

/-! ## 5. Panel Discretization Bound `E_disc` -/

set_option maxHeartbeats 600000 in
/-- Pointwise panel frequency bound on `√(E[(D_sin(w) / w)²])` for `w ∈ (wa, wb]`. -/
private lemma D_sin_norm_div_w_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {r r_hi V_lo V_hi α u₁ cA4_max KA KB wa wb w : ℝ}
    (hr0 : 0 < r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (hα : 0 < α) (ha_le : ∀ j, |a j| ≤ α)
    (hu₁_cond : 0 < 1 - u₁ ^ 2 / 3)
    (ha46 : 30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2)
    (hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1)
    (hcA4 : |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max)
    (hKA0 : 0 ≤ KA)
    (hKA : (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA)
    (hKB0 : 0 ≤ KB)
    (hKB : let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
        let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
        a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
          a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB)
    (hwa0 : 0 ≤ wa) (hw_lo : wa < w) (hw_hi : w ≤ wb) (hwb_cut : wb ≤ u₁ / α) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let ω_min := 1 - r_hi ^ 2
    let S4_w := V_hi * α ^ 2 * wb ^ 3
    let x4 := (1 / 2) * cA4_max * S4_w * wb
    let EA := KA * V_hi * α ^ 4 * wb ^ 6
    let rad := Real.exp (-(ω_min * V_lo * wa ^ 2)) *
      (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
       Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
       2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
    Real.sqrt (E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
      Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)) ≤
      if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad := by
  intro Y v ω ω_min S4_w x4 EA rad
  have hr1 : r < 1 := lt_of_le_of_lt hrhi hrhi1
  have hw_pos : 0 < w := lt_of_le_of_lt hwa0 hw_lo
  have hwb_pos : 0 < wb := lt_of_lt_of_le hw_pos hw_hi
  have hv_nn : 0 ≤ v := pow_sum_two_nonneg a
  have hVhi_nn : 0 ≤ V_hi := hv_nn.trans hVhi
  have hω_pos : 0 < ω := by dsimp [ω]; nlinarith
  have hωmin_nn : 0 ≤ ω_min := by dsimp [ω_min]; nlinarith
  have hωmin_le : ω_min ≤ ω := by dsimp [ω_min, ω]; nlinarith
  have hcA4_nn : 0 ≤ cA4_max := (abs_nonneg _).trans hcA4
  -- Main bound `≤ √rad`.
  have hrad_bd :
      Real.sqrt (E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)) ≤ Real.sqrt rad := by
    apply Real.sqrt_le_sqrt
    have hdiv_out : E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2) =
        E (fun x => (T r (fun y => Real.sin (w * Y y)) x -
          Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) ^ 2) / w ^ 2 := by
      have hrew : (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
          Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2) =
          fun x => (1 / w ^ 2) * (T r (fun y => Real.sin (w * Y y)) x -
            Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) ^ 2 :=
        funext fun x => by ring
      rw [hrew, E_smul]; ring
    rw [hdiv_out, div_le_iff₀ (sq_pos_of_pos hw_pos)]
    refine (E_T_sin_sub_sq_le a r w).trans ?_
    let u : ι → ℝ := fun j => w * |a j|
    have hu_nn : ∀ j, 0 ≤ u j := fun j => by dsimp [u]; positivity
    have hu_le : ∀ j, u j ≤ u₁ := fun j => by
      dsimp [u]
      calc w * |a j| ≤ wb * α := mul_le_mul hw_hi (ha_le j) (abs_nonneg _) hwb_pos.le
        _ ≤ (u₁ / α) * α := mul_le_mul_of_nonneg_right hwb_cut hα.le
        _ = u₁ := div_mul_cancel₀ u₁ hα.ne'
    have hA_even : ∀ j, 1 - ω * Real.sin (w * a j) ^ 2 = 1 - ω * Real.sin (u j) ^ 2 := fun j => by
      dsimp [u]
      rcases le_total 0 (a j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, neg_sq]
    have hB_even : ∀ j, Real.cos (w * a j) * Real.cos (r * w * a j) +
          r * Real.sin (w * a j) * Real.sin (r * w * a j) =
        Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j) := fun j => by
      dsimp [u]
      rcases le_total 0 (a j) with h | h
      · rw [abs_of_nonneg h, mul_assoc]
      · rw [abs_of_nonpos h]
        have h1 : w * -a j = -(w * a j) := by ring
        rw [h1]
        have h2 : r * -(w * a j) = -(r * w * a j) := by ring
        rw [h2, Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg]; ring
    have hrewA : ∏ j : ι, (1 - (1 - r ^ 2) * Real.sin (w * a j) ^ 2) =
        ∏ j : ι, (1 - ω * Real.sin (u j) ^ 2) := Finset.prod_congr rfl fun j _ => hA_even j
    have hrewB : ∏ j : ι, (Real.cos (w * a j) * Real.cos (r * w * a j) +
          r * Real.sin (w * a j) * Real.sin (r * w * a j)) =
        ∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) :=
      Finset.prod_congr rfl fun j _ => hB_even j
    rw [hrewA, hrewB]
    set cA4 : ℝ := ω * (3 * r ^ 2 - 1) / 6
    set cB4 : ℝ := ω * (3 * r ^ 2 - 1) / 12
    have hremA : ∀ j, 0 < 1 - ω * Real.sin (u j) ^ 2 ∧
        Real.log (1 - ω * Real.sin (u j) ^ 2) + ω * u j ^ 2 - cA4 * u j ^ 4 ≤ KA * u j ^ 6 := fun j => by
      obtain ⟨hpos, hle⟩ := remainder_A_le hr0 hr1 (hu_nn j) (hu_le j) hu₁_cond
      exact ⟨hpos, hle.trans (mul_le_mul_of_nonneg_right hKA (pow_nonneg (hu_nn j) 6))⟩
    have hremB : ∀ j, 0 < Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j) ∧
        -Real.log (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) -
          (ω / 2) * u j ^ 2 + cB4 * u j ^ 4 ≤ KB * u j ^ 6 := fun j => by
      obtain ⟨hpos, hle⟩ := neg_remainder_B_le hr0 hr1 (hu_nn j) (hu_le j) ha46 hy_lt1
      exact ⟨hpos, hle.trans (mul_le_mul_of_nonneg_right hKB (pow_nonneg (hu_nn j) 6))⟩
    set S4 : ℝ := ∑ j : ι, u j ^ 4
    set S6 : ℝ := ∑ j : ι, u j ^ 6
    set X : ℝ := (cA4 / 2) * S4
    set RA : ℝ := ∑ j : ι, (Real.log (1 - ω * Real.sin (u j) ^ 2) + ω * u j ^ 2 - cA4 * u j ^ 4)
    set RB : ℝ := ∑ j : ι, (Real.log (Real.cos (u j) * Real.cos (r * u j) +
      r * Real.sin (u j) * Real.sin (r * u j)) + (ω / 2) * u j ^ 2 - cB4 * u j ^ 4)
    have hS2 : ∑ j : ι, u j ^ 2 = v * w ^ 2 := by
      unfold v pow_sum; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by dsimp [u]; rw [mul_pow, sq_abs]; ring
    have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun j _ => pow_nonneg (hu_nn j) 4
    have hS6_nn : 0 ≤ S6 := Finset.sum_nonneg fun j _ => pow_nonneg (hu_nn j) 6
    have hS4_le : S4 ≤ V_hi * α ^ 2 * w ^ 4 := by
      calc S4 = ∑ j : ι, w ^ 4 * (a j ^ 2 * a j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [u]; rw [mul_pow, show |a j| ^ 4 = (|a j| ^ 2) ^ 2 by ring, sq_abs]; ring
        _ ≤ ∑ j : ι, w ^ 4 * (α ^ 2 * a j ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : a j ^ 2 ≤ α ^ 2 := by
              rw [← sq_abs (a j)]; exact sq_le_sq' (by linarith [abs_nonneg (a j), ha_le j]) (ha_le j)
            gcongr
        _ = v * α ^ 2 * w ^ 4 := by
            unfold v pow_sum; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ V_hi * α ^ 2 * w ^ 4 := by gcongr
    have hS6_le : S6 ≤ V_hi * α ^ 4 * w ^ 6 := by
      calc S6 = ∑ j : ι, w ^ 6 * (a j ^ 4 * a j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [u]; rw [mul_pow, show |a j| ^ 6 = (|a j| ^ 2) ^ 3 by ring, sq_abs]; ring
        _ ≤ ∑ j : ι, w ^ 6 * (α ^ 4 * a j ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : a j ^ 4 ≤ α ^ 4 := by
              have hj2 : a j ^ 2 ≤ α ^ 2 := by
                rw [← sq_abs (a j)]; exact sq_le_sq' (by linarith [abs_nonneg (a j), ha_le j]) (ha_le j)
              have h4 : a j ^ 4 = (a j ^ 2) ^ 2 := by ring
              have h4' : α ^ 4 = (α ^ 2) ^ 2 := by ring
              rw [h4, h4']; exact pow_le_pow_left₀ (sq_nonneg _) hj2 2
            gcongr
        _ = v * α ^ 4 * w ^ 6 := by
            unfold v pow_sum; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ V_hi * α ^ 4 * w ^ 6 := by gcongr
    have hprodA : ∏ j : ι, (1 - ω * Real.sin (u j) ^ 2) =
        Real.exp (-(ω * v * w ^ 2)) * Real.exp (2 * X) * Real.exp RA := by
      have h1 : ∏ j : ι, (1 - ω * Real.sin (u j) ^ 2) =
          Real.exp (∑ j : ι, Real.log (1 - ω * Real.sin (u j) ^ 2)) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => (Real.exp_log (hremA j).1).symm
      rw [h1, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsum : RA = (∑ j : ι, Real.log (1 - ω * Real.sin (u j) ^ 2)) + ω * (v * w ^ 2) - cA4 * S4 := by
        dsimp [RA, S4]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hS2]
      dsimp [X]; linarith
    have hprodB : ∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) =
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.exp X * Real.exp RB := by
      have h1 : ∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j)) =
          Real.exp (∑ j : ι, Real.log (Real.cos (u j) * Real.cos (r * u j) +
            r * Real.sin (u j) * Real.sin (r * u j))) := by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => (Real.exp_log (hremB j).1).symm
      rw [h1, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsum : RB = (∑ j : ι, Real.log (Real.cos (u j) * Real.cos (r * u j) +
            r * Real.sin (u j) * Real.sin (r * u j))) + (ω / 2) * (v * w ^ 2) - cB4 * S4 := by
        dsimp [RB, S4]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hS2]
      have hcb : cB4 = cA4 / 2 := by dsimp [cA4, cB4]; ring
      dsimp [X]; rw [hcb] at hsum; linarith
    have hid : (∏ j : ι, (1 - ω * Real.sin (u j) ^ 2)) -
        2 * Real.exp (-(ω * v * w ^ 2 / 2)) *
          (∏ j : ι, (Real.cos (u j) * Real.cos (r * u j) + r * Real.sin (u j) * Real.sin (r * u j))) +
        Real.exp (-(ω * v * w ^ 2)) =
        Real.exp (-(ω * v * w ^ 2)) *
          ((Real.exp X - 1) ^ 2 + Real.exp (2 * X) * (Real.exp RA - 1) +
            2 * Real.exp X * (1 - Real.exp RB)) := by
      rw [hprodA, hprodB]
      have he2 : Real.exp (-(ω * v * w ^ 2 / 2)) * Real.exp (-(ω * v * w ^ 2 / 2)) =
          Real.exp (-(ω * v * w ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      have heX2 : Real.exp (2 * X) = Real.exp X ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
      rw [heX2, ← he2]; ring
    rw [hid]
    have hX_abs : |X| ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * w ^ 4 := by
      dsimp [X]; rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hS4_nn]
      have h1 : |cA4| / 2 * S4 ≤ cA4_max / 2 * (V_hi * α ^ 2 * w ^ 4) :=
        mul_le_mul (div_le_div_of_nonneg_right hcA4 (by norm_num)) hS4_le hS4_nn (by positivity)
      linarith
    have hX_le_x4 : |X| ≤ x4 := by
      dsimp [x4, S4_w]
      have hw4 : w ^ 4 ≤ wb ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
      calc |X| ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * w ^ 4 := hX_abs
        _ ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * wb ^ 4 := by gcongr
        _ = (1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb := by ring
    have hRA_le : RA ≤ KA * S6 := by
      dsimp [RA, S6]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hremA j).2
    have hRA_le_EA : RA ≤ EA := by
      dsimp [EA]
      have hw6 : w ^ 6 ≤ wb ^ 6 := pow_le_pow_left₀ hw_pos.le hw_hi 6
      calc RA ≤ KA * S6 := hRA_le
        _ ≤ KA * (V_hi * α ^ 4 * w ^ 6) := mul_le_mul_of_nonneg_left hS6_le hKA0
        _ ≤ KA * (V_hi * α ^ 4 * wb ^ 6) := by gcongr
        _ = KA * V_hi * α ^ 4 * wb ^ 6 := by ring
    have hnegRB_le : -RB ≤ KB * S6 := by
      dsimp [RB, S6]; rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := (hremB j).2; linarith
    have he0_le : Real.exp (-(ω * v * w ^ 2)) ≤ Real.exp (-(ω_min * V_lo * wa ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h1 : ω_min * V_lo ≤ ω * v := mul_le_mul hωmin_le hVlo hVlo0 hω_pos.le
      have h2 : wa ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hwa0 hw_lo.le 2
      have h3 : ω_min * V_lo * wa ^ 2 ≤ ω * v * w ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg wa) (mul_nonneg hω_pos.le hv_nn)
      linarith
    have ht1 : (Real.exp X - 1) ^ 2 ≤ ((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 * w ^ 2 := by
      have h1 := abs_exp_sub_one_le X
      have h2 : |X| * Real.exp |X| ≤ ((1 / 2) * cA4_max * S4_w * Real.exp x4) * w := by
        have hw3 : w ^ 3 ≤ wb ^ 3 := pow_le_pow_left₀ hw_pos.le hw_hi 3
        have hXw : |X| ≤ (1 / 2) * cA4_max * S4_w * w := by
          dsimp [S4_w]
          calc |X| ≤ (1 / 2) * cA4_max * V_hi * α ^ 2 * w ^ 4 := hX_abs
            _ = (1 / 2) * cA4_max * (V_hi * α ^ 2 * w ^ 3) * w := by ring
            _ ≤ (1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * w := by gcongr
        have heX : Real.exp |X| ≤ Real.exp x4 := Real.exp_le_exp.mpr hX_le_x4
        have hmul := mul_le_mul hXw heX (Real.exp_pos _).le (by positivity)
        linarith
      have hsq : |Real.exp X - 1| ^ 2 ≤ (((1 / 2) * cA4_max * S4_w * Real.exp x4) * w) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
      rw [sq_abs, mul_pow] at hsq; exact hsq
    have ht2 : Real.exp (2 * X) * (Real.exp RA - 1) ≤
        Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 := by
      have hRA_exp : Real.exp RA - 1 ≤ (KA * (V_hi * α ^ 4 * w ^ 6)) * Real.exp EA :=
        exp_sub_one_le_of_le (by positivity) (hRA_le.trans (mul_le_mul_of_nonneg_left hS6_le hKA0)) hRA_le_EA
      have he2X : Real.exp (2 * X) ≤ Real.exp (2 * x4) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hX_le_x4).2])
      have hw4 : w ^ 4 ≤ wb ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
      calc Real.exp (2 * X) * (Real.exp RA - 1)
          ≤ Real.exp (2 * X) * ((KA * (V_hi * α ^ 4 * w ^ 6)) * Real.exp EA) :=
            mul_le_mul_of_nonneg_left hRA_exp (Real.exp_pos _).le
        _ ≤ Real.exp (2 * x4) * ((KA * (V_hi * α ^ 4 * w ^ 6)) * Real.exp EA) :=
            mul_le_mul_of_nonneg_right he2X (by positivity)
        _ = (Real.exp (2 * x4) * Real.exp EA) * (KA * V_hi * α ^ 4 * w ^ 4) * w ^ 2 := by ring
        _ = Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * w ^ 4) * w ^ 2 := by rw [← Real.exp_add]
        _ ≤ Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw4 (by positivity)) (Real.exp_pos _).le)
              (sq_nonneg w)
    have ht3 : 2 * Real.exp X * (1 - Real.exp RB) ≤
        2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 := by
      have h1RB : 1 - Real.exp RB ≤ KB * (V_hi * α ^ 4 * w ^ 6) := by
        have hlin := Real.add_one_le_exp RB
        have h2 := mul_le_mul_of_nonneg_left hS6_le hKB0
        linarith
      have heX : Real.exp X ≤ Real.exp x4 := Real.exp_le_exp.mpr (abs_le.mp hX_le_x4).2
      have hw4 : w ^ 4 ≤ wb ^ 4 := pow_le_pow_left₀ hw_pos.le hw_hi 4
      calc 2 * Real.exp X * (1 - Real.exp RB)
          ≤ 2 * Real.exp X * (KB * (V_hi * α ^ 4 * w ^ 6)) :=
            mul_le_mul_of_nonneg_left h1RB (by positivity)
        _ ≤ 2 * Real.exp x4 * (KB * (V_hi * α ^ 4 * w ^ 6)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heX (by norm_num)) (by positivity)
        _ = 2 * Real.exp x4 * (KB * V_hi * α ^ 4 * w ^ 4) * w ^ 2 := by ring
        _ ≤ 2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) * w ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw4 (by positivity)) (by positivity))
              (sq_nonneg w)
    have hsum_bd : (Real.exp X - 1) ^ 2 + Real.exp (2 * X) * (Real.exp RA - 1) +
        2 * Real.exp X * (1 - Real.exp RB) ≤
        (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
          Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
          2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4)) * w ^ 2 := by linarith
    have hinner_nn : 0 ≤ ((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
        Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
        2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) := by positivity
    calc Real.exp (-(ω * v * w ^ 2)) *
          ((Real.exp X - 1) ^ 2 + Real.exp (2 * X) * (Real.exp RA - 1) +
            2 * Real.exp X * (1 - Real.exp RB))
        ≤ Real.exp (-(ω * v * w ^ 2)) *
          ((((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
            Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
            2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4)) * w ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos _).le
      _ ≤ Real.exp (-(ω_min * V_lo * wa ^ 2)) *
          ((((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
            Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
            2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4)) * w ^ 2) :=
          mul_le_mul_of_nonneg_right he0_le (by positivity)
      _ = rad * w ^ 2 := by dsimp [rad]; ring
  split_ifs with hwa_pos
  · refine le_min ?_ hrad_bd
    have hE2 : E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2) ≤ (2 / wa) ^ 2 := by
      calc E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
            Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)
          ≤ E (fun _ : ι → Bool => (2 / wa) ^ 2) := by
            refine E_mono fun x => ?_
            have h1 : |T r (fun y => Real.sin (w * Y y)) x -
                Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| / w ≤ 2 / wa :=
              calc |T r (fun y => Real.sin (w * Y y)) x -
                    Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| / w
                  ≤ 2 / w := div_le_div_of_nonneg_right (abs_D_sin_le_two a hr0 hr1 w x) hw_pos.le
                _ ≤ 2 / wa := div_le_div_of_nonneg_left (by norm_num) hwa_pos hw_lo.le
            rw [← sq_abs, abs_div, abs_of_pos hw_pos]
            exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg (T r (fun y => Real.sin (w * Y y)) x -
              Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))) hw_pos.le]) h1
        _ = (2 / wa) ^ 2 := E_const _
    calc Real.sqrt _ ≤ Real.sqrt ((2 / wa) ^ 2) := Real.sqrt_le_sqrt hE2
      _ = 2 / wa := Real.sqrt_sq (by positivity)
  · exact hrad_bd

/-- Uniform upper bound on `√(E[G(w)²])` for `w > 0` (used for integrability on `(0, Ω_cut]`). -/
private lemma erf_diff_norm_le_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r w : ℝ} (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hr1 : r < 1) (hw : 0 < w) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let M_Y : ℝ := ∑ j : ι, |a j|
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    Real.sqrt (E (fun x => G w x ^ 2)) ≤ (2 / Real.pi) * (2 * M_Y) := by
  intro Y v ω M_Y G
  have hM_nn : 0 ≤ M_Y := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hY_le_M : ∀ y : ι → Bool, |Y y| ≤ M_Y := fun y => by
    dsimp [Y, radSum, M_Y]
    calc |∑ j : ι, a j * sgn (y j)| ≤ ∑ j : ι, |a j * sgn (y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |a j| := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul]; cases y j <;> simp [sgn]
  have hG_abs : ∀ x : ι → Bool, |G w x| ≤ (2 / Real.pi) * (2 * M_Y) := by
    intro x
    have hT_sin : |T r (fun y => Real.sin (w * Y y)) x| ≤ w * M_Y := by
      unfold T
      calc |∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)|
          ≤ ∑ y : ι → Bool, |(∏ i, kfac r (x i) (y i)) * Real.sin (w * Y y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : ι → Bool, (∏ i, kfac r (x i) (y i)) * (w * M_Y) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have hk_nn : 0 ≤ ∏ i, kfac r (x i) (y i) := Finset.prod_nonneg fun i _ => by
              unfold kfac; split_ifs <;> linarith
            rw [abs_mul, abs_of_nonneg hk_nn]
            apply mul_le_mul_of_nonneg_left _ hk_nn
            calc |Real.sin (w * Y y)| ≤ |w * Y y| := Real.abs_sin_le_abs
              _ = w * |Y y| := by rw [abs_mul, abs_of_pos hw]
              _ ≤ w * M_Y := mul_le_mul_of_nonneg_left (hY_le_M y) hw.le
        _ = w * M_Y := by rw [← Finset.sum_mul, kernel_sum_one, one_mul]
    have hR_sin : |Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| ≤ w * M_Y := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(ω * v * w ^ 2 / 2)) ≤ 1 := by
        have hω : 0 < ω := by dsimp [ω]; nlinarith
        have hv : 0 ≤ v := pow_sum_two_nonneg a
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-(ω * v * w ^ 2 / 2)) * |Real.sin (r * w * Y x)|
          ≤ 1 * |r * w * Y x| := mul_le_mul hexp1 Real.abs_sin_le_abs (abs_nonneg _) zero_le_one
        _ = r * w * |Y x| := by rw [one_mul, abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos hw]
        _ ≤ 1 * w * M_Y := by
            have h1 : r * w ≤ 1 * w := mul_le_mul_of_nonneg_right hr1.le hw.le
            exact mul_le_mul h1 (hY_le_M x) (abs_nonneg _) (by positivity)
        _ = w * M_Y := by ring
    have hD_le : |T r (fun y => Real.sin (w * Y y)) x -
        Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)| ≤ 2 * (w * M_Y) :=
      (abs_sub _ _).trans (by linarith)
    have hexp1 : Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity))
    dsimp [G]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi), abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos hw]
    calc (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
          |T r (fun y => Real.sin (w * Y y)) x -
            Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)|
        ≤ (2 / Real.pi) * (1 / w) * (2 * (w * M_Y)) := by gcongr
      _ = (2 / Real.pi) * (2 * M_Y) := by field_simp [hw.ne']
  have hE_le : E (fun x => G w x ^ 2) ≤ ((2 / Real.pi) * (2 * M_Y)) ^ 2 := by
    calc E (fun x => G w x ^ 2) ≤ E (fun _ : ι → Bool => ((2 / Real.pi) * (2 * M_Y)) ^ 2) := by
          refine E_mono fun x => ?_
          rw [← sq_abs (G w x)]
          exact sq_le_sq' (by linarith [abs_nonneg (G w x), hG_abs x]) (hG_abs x)
      _ = ((2 / Real.pi) * (2 * M_Y)) ^ 2 := E_const _
  calc Real.sqrt (E (fun x => G w x ^ 2))
      ≤ Real.sqrt (((2 / Real.pi) * (2 * M_Y)) ^ 2) := Real.sqrt_le_sqrt hE_le
    _ = (2 / Real.pi) * (2 * M_Y) := Real.sqrt_sq (by positivity)

/-- **Panel Discretization Bound `E_disc` (Proposition 5.6(2)(ii)):**
For any contiguous panel cover `IsPanelCover 0 (u₁ / α) panels`,
`‖∫_{w ∈ (0, u₁/α]} (2/π) (e^{-w²/(4 β₀²)} / w) D_sin(w) dw‖₂ ≤ erfDiscBound ... panels`. -/
theorem erf_disc_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r r_hi V_lo V_hi α u₁ cA4_max KA KB : ℝ} {panels : List (ℝ × ℝ)}
    (hβ₀ : 0 < β₀) (hr0 : 0 < r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (hα : 0 < α) (ha_le : ∀ j, |a j| ≤ α)
    (_hu₁_pos : 0 < u₁) (hu₁_cond : 0 < 1 - u₁ ^ 2 / 3)
    (ha46 : 30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2)
    (hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1)
    (hcA4 : |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max)
    (hKA0 : 0 ≤ KA)
    (hKA : (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA)
    (hKB0 : 0 ≤ KB)
    (hKB : let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
        let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
        a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
          a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB)
    (hpanels : IsPanelCover 0 (u₁ / α) panels) :
    let Y := radSum a
    let v := pow_sum a 2
    let ω := 1 - r ^ 2
    let G : ℝ → (ι → Bool) → ℝ := fun w x =>
      (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
        (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
    Real.sqrt (E (fun x => (∫ w in Ioc 0 (u₁ / α), G w x) ^ 2)) ≤
      erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB panels := by
  intro Y v ω G
  set Ω_cut : ℝ := u₁ / α
  have hr1 : r < 1 := lt_of_le_of_lt hrhi hrhi1
  have hG_int : ∀ x : ι → Bool, IntegrableOn (fun w => G w x) (Ioc 0 Ω_cut) volume := fun x =>
    (integrableOn_erf_diff_integrand a hβ₀ hr0 hr1 x).mono_set Set.Ioc_subset_Ioi_self
  have hcont_N : ContinuousOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc 0 Ω_cut) :=
    continuousOn_erf_diff_norm a β₀ r fun w hw => ne_of_gt hw.1
  have hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc 0 Ω_cut) volume :=
    (integrableOn_const (C := (2 / Real.pi) * (2 * ∑ j : ι, |a j|)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont_N.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact erf_diff_norm_le_const a hβ₀ hr0 hr1 hw.1))
  have hmink := sqrt_E_integral_sq_le hG_int hN_int
  refine hmink.trans ?_
  rw [setIntegral_Ioc_panelCover hpanels hN_int]
  unfold erfDiscBound
  suffices hsub : ∀ {a₀ b₀ : ℝ} {ps : List (ℝ × ℝ)},
      0 ≤ a₀ → b₀ ≤ Ω_cut → IsPanelCover a₀ b₀ ps →
      IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc a₀ b₀) volume →
      (ps.map fun p => ∫ w in Ioc p.1 p.2, Real.sqrt (E (fun x => G w x ^ 2))).sum ≤
      (2 / Real.pi) * (ps.map fun p =>
        erfPanelTerm β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB p.1 p.2).sum from
    hsub le_rfl le_rfl hpanels hN_int
  intro a₀ b₀ ps ha₀ hb₀ hcov hInt
  induction hcov with
  | nil _ => simp
  | @cons wa wb z rest hwa_wb hrest ih =>
    have hwb_z : wb ≤ z := hrest.le
    have hInt1 : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc wa wb) volume :=
      hInt.mono_set (Set.Ioc_subset_Ioc_right hwb_z)
    have hInt2 : IntegrableOn (fun w => Real.sqrt (E (fun x => G w x ^ 2))) (Ioc wb z) volume :=
      hInt.mono_set (Set.Ioc_subset_Ioc_left hwa_wb)
    simp only [List.map_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ (ih (ha₀.trans hwa_wb) hb₀ hInt2)
    set S4_w := V_hi * α ^ 2 * wb ^ 3
    set x4 := (1 / 2) * cA4_max * S4_w * wb
    set EA := KA * V_hi * α ^ 4 * wb ^ 6
    set rad := Real.exp (-((1 - r_hi ^ 2) * V_lo * wa ^ 2)) *
      (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
       Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
       2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
    set ratio := if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad
    set C : ℝ := (2 / Real.pi) * Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) * ratio
    have hpanel_pt : ∀ w ∈ Ioc wa wb, Real.sqrt (E (fun x => G w x ^ 2)) ≤ C := by
      intro w hw
      have hG_eq : Real.sqrt (E (fun x => G w x ^ 2)) =
          (2 / Real.pi) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) *
            Real.sqrt (E (fun x => ((T r (fun y => Real.sin (w * Y y)) x -
              Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2)) := by
        have hsq : (fun x => G w x ^ 2) = fun x =>
            ((2 / Real.pi) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2))) ^ 2 *
              ((T r (fun y => Real.sin (w * Y y)) x -
                Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x)) / w) ^ 2 := by
          funext x; dsimp [G]; ring
        rw [hsq, E_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [hG_eq]
      have hexp_le : Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) ≤ Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hwa2 : wa ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ ha₀ hw.1.le 2
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hratio_bd := D_sin_norm_div_w_le a hr0 hrhi hrhi1 hVlo0 hVlo hVhi hα ha_le
        hu₁_cond ha46 hy_lt1 hcA4 hKA0 hKA hKB0 hKB ha₀ hw.1 hw.2 (hwb_z.trans hb₀)
      have h1 : (2 / Real.pi) * Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) ≤
          (2 / Real.pi) * Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      exact mul_le_mul h1 hratio_bd (Real.sqrt_nonneg _) (by positivity)
    calc ∫ w in Ioc wa wb, Real.sqrt (E (fun x => G w x ^ 2))
        ≤ ∫ _w in Ioc wa wb, C :=
          setIntegral_mono_on hInt1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpanel_pt
      _ = (wb - wa) * C := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hwa_wb]
      _ = (2 / Real.pi) * erfPanelTerm β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB wa wb := by
          unfold erfPanelTerm; dsimp [C, ratio, rad, EA, x4, S4_w]; ring

end YuQ9.Tails


