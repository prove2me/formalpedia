-- Prove2me | Definitions.hex_98.hex_02.Def_YuQ9_Tails_LowBeta
-- name    : YuQ9_Tails_LowBeta
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:56:57.284815+00:00
-- url     : https://prove2.me/theorems/98028b77-533f-58a0-8f97-e80feffb2d37
-- title:
--   Upstream lift: YuQ9.Tails.LowBeta
-- statement:
--   Verbatim lift of the upstream file YuQ9.Tails.LowBeta from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: **`exp_y` Upper Bound (Proposition 5.6(1), `α > 0`):** For `g > 0`, `α > 0`, `0 ≤ V_lo ≤ v = ∑ a_j²`, and `∀ j, |a_j| ≤ α`: `E[exp(-g Y²)] ≤ 1 / √(1 + 2 g V_lo) + erfc(π / (4 α √g))`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names; no absolute-value bars were rewritten, because no card in this import closure defines its own absolute value.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Mathlib
import Definitions.hex_b4.hex_bb.Def_QStab_Basic_Defs
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_1f.hex_13.Def_YuQ9_Tails_Gaussian
import Definitions.hex_39.hex_16.Def_YuQ9_Tails_LowBetaAux
import Definitions.hex_27.hex_94.Def_YuQ9_Tails_LowBetaErf
import Definitions.hex_0e.hex_a2.Def_YuQ9_Tails_Weven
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
import Mathlib.Topology.Order.IntermediateValue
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
import Mathlib.Topology.Order.IntermediateValue


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.LowBeta`: Low-`β` Gaussian-Chaos Cuts (`exp_y` and `erf_lin`, Section 5.6)

Formalizes Proposition 5.6 (`prop:lowb`) of `refs/yu_q9_end_to_end_proof.tex`, matching
`exp_gy2_bounds_arb` and `erf_lin_err_arb` in `exact_q9.py` verbatim:

1. **Part (1) — Two-sided `E[exp(-g Y²)]` bounds (`exp_y`):**
   - `exp_y_upper`, `exp_y_lower`, `exp_y_lower_u0` (at `u₀ = 5/4`), and `exp_y_zero_alpha`:
     `(1 + 2 g V_hi)^{-1/2} - 3 c₀ α² (2 g)² h_max - 2 erfc(u₀ / (2 α √g)) ≤ E[exp(-g Y²)] ≤ (1 + 2 g V_lo)^{-1/2} + erfc(π / (4 α √g))`.
2. **Part (2) — Self-adjoint `erf(β₀ Y)` regression cut (`erf_lin`):**
   - Matched geometric-mean scale `betaStar = (γ_min² γ_max²)^{1/4}` (`gammaSq`, from `LowBetaErf`).
   - Frullani shift error `erfShiftBound = min erfShiftPlain erfShiftRefined` (`erf_shift_norm_le`).
   - High-frequency tail error `erfTailBound` (`erf_tail_norm_le`, from `LowBetaErf`).
   - Panel discretization error `erfDiscBound` (`erf_disc_norm_le`, from `LowBetaErf`).
   - Combined headline theorems `erf_lin_bound` (`α > 0`) and `erf_lin_bound_zero_alpha` (`α = 0`):
     `|E[T_r c · erf(β₀ Y) - c · erf(β_* Y)]| ≤ √(1 - B_lo) · (E_shift + E_disc + E_tail)`.
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter QStab QStab.HC
open scoped Topology

/-! ## Part 1: Two-Sided `E[exp(-g Y²)]` Bounds (`exp_y`) -/

section ExpY

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`exp_y` Upper Bound (Proposition 5.6(1), `α > 0`):**
For `g > 0`, `α > 0`, `0 ≤ V_lo ≤ v = ∑ a_j²`, and `∀ j, |a_j| ≤ α`:
`E[exp(-g Y²)] ≤ 1 / √(1 + 2 g V_lo) + erfc(π / (4 α √g))`. -/
theorem exp_y_upper (a : ι → ℝ) {g α V_lo : ℝ}
    (hg : 0 < g) (hα : 0 < α) (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2)
    (ha_le : ∀ j, |a j| ≤ α) :
    E (fun z => Real.exp (-(g * radSum a z ^ 2))) ≤
      1 / Real.sqrt (1 + 2 * g * V_lo) + erfc (Real.pi / (4 * α * Real.sqrt g)) := by
  set σ : ℝ := 1 / Real.sqrt (2 * g)
  have hσ : 0 < σ := by positivity
  have hσ2 : 2 * σ ^ 2 = 1 / g := by
    dsimp [σ]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]; field_simp [hg.ne']
  have hrew : (fun z : ι → Bool => Real.exp (-(g * radSum a z ^ 2))) =
      fun z => Real.exp (-(radSum a z ^ 2) / (2 * σ ^ 2)) := by
    funext z; rw [hσ2]; congr 1; field_simp [hg.ne']
  rw [hrew]
  refine (E_exp_neg_div_two_sq_le a hα hσ ha_le).trans ?_
  have hmain : σ / Real.sqrt (σ ^ 2 + pow_sum a 2) ≤ 1 / Real.sqrt (1 + 2 * g * V_lo) := by
    have hv_nn : 0 ≤ pow_sum a 2 := pow_sum_two_nonneg a
    have heq : σ / Real.sqrt (σ ^ 2 + pow_sum a 2) = 1 / Real.sqrt (1 + 2 * g * pow_sum a 2) := by
      have harg : σ ^ 2 + pow_sum a 2 = σ ^ 2 * (1 + 2 * g * pow_sum a 2) := by
        have hσ2' : σ ^ 2 = 1 / (2 * g) := by
          dsimp [σ]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        rw [hσ2']; field_simp [hg.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      have hs : Real.sqrt (1 + 2 * g * pow_sum a 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hσ.ne', hs]
    rw [heq]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith))
  have htail : 2 * stdNormalTail (Real.pi * σ / (2 * α)) = erfc (Real.pi / (4 * α * Real.sqrt g)) := by
    rw [two_mul_stdNormalTail]
    congr 1
    dsimp [σ]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) g]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hα.ne', hsg, hs2_ne]
    nlinarith [hs2]
  linarith

/-- **`exp_y` Lower Bound (Proposition 5.6(1), general `u₀ ∈ (0, π/2)`, `α > 0`):**
For `g > 0`, `α > 0`, `0 < u₀ < π/2`, `0 ≤ V_lo ≤ v ≤ V_hi`, and `∀ j, |a_j| ≤ α`:
`1 / √(1 + 2 g V_hi) - 3 c₀ α² (2 g)² h_max - 2 erfc(u₀ / (2 α √g)) ≤ E[exp(-g Y²)]`. -/
theorem exp_y_lower (a : ι → ℝ) {g α u₀ V_lo V_hi : ℝ}
    (hg : 0 < g) (hα : 0 < α) (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < Real.pi / 2)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (ha_le : ∀ j, |a j| ≤ α) :
    let c₀ := (-Real.log (Real.cos u₀) - u₀ ^ 2 / 2) / u₀ ^ 4
    let v_pk := min V_hi (max V_lo (1 / (3 * g)))
    let h_max := v_pk / ((1 + 2 * g * v_pk) ^ 2 * Real.sqrt (1 + 2 * g * v_pk))
    1 / Real.sqrt (1 + 2 * g * V_hi) - 3 * c₀ * α ^ 2 * (2 * g) ^ 2 * h_max -
      2 * erfc (u₀ / (2 * α * Real.sqrt g)) ≤
      E (fun z => Real.exp (-(g * radSum a z ^ 2))) := by
  intro c₀ v_pk h_max
  obtain ⟨hc₀_pos, hc₀_bd⟩ := neg_log_cos_sub_half_sq_le hu₀_pos hu₀_lt
  rw [hubbard_stratonovich_radSum a hg.le]
  set v : ℝ := pow_sum a 2
  have hv_nn : 0 ≤ v := pow_sum_two_nonneg a
  set M : ℝ := u₀ / (α * Real.sqrt (2 * g))
  have hM : 0 ≤ M := by positivity
  have hs4_le : ∑ j : ι, a j ^ 4 ≤ α ^ 2 * v := by
    unfold v pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : a j ^ 2 ≤ α ^ 2 := by
      rw [← sq_abs (a j)]
      exact sq_le_sq' (by linarith [abs_nonneg (a j), ha_le j]) (ha_le j)
    have h4 : a j ^ 4 = a j ^ 2 * a j ^ 2 := by ring
    rw [h4]; exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
  have hpt : ∀ z : ℝ,
      (Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4) -
        2 * Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z ≤
      (∏ j : ι, Real.cos (Real.sqrt (2 * g) * a j * z)) * stdNormalPdf z := by
    intro z
    apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
    by_cases hz : M < |z|
    · have hind : Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z = 1 :=
        Set.indicator_of_mem (show z ∈ {z : ℝ | M < |z|} from hz) _
      rw [hind, mul_one]
      have hprod_ge : -1 ≤ ∏ j : ι, Real.cos (Real.sqrt (2 * g) * a j * z) := by
        have habs : |∏ j : ι, Real.cos (Real.sqrt (2 * g) * a j * z)| ≤ 1 := by
          rw [Finset.abs_prod]
          calc ∏ j : ι, |Real.cos (Real.sqrt (2 * g) * a j * z)| ≤ ∏ _j : ι, (1 : ℝ) :=
                Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => Real.abs_cos_le_one _)
            _ = 1 := Finset.prod_const_one
        exact (abs_le.mp habs).1
      have hexp_le1 : Real.exp (-(g * v * z ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hsub_le1 : 1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4 ≤ 1 := by
        have : 0 ≤ c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4 := by positivity
        linarith
      have hterm_le1 : Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4) ≤ 1 :=
        calc Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4)
            ≤ Real.exp (-(g * v * z ^ 2)) * 1 := mul_le_mul_of_nonneg_left hsub_le1 (Real.exp_pos _).le
          _ ≤ 1 := by linarith
      linarith
    · have hz_le : |z| ≤ M := le_of_not_gt hz
      have hind : Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z = 0 :=
        Set.indicator_of_notMem (show z ∉ {z : ℝ | M < |z|} from not_lt.mpr hz_le) _
      rw [hind, mul_zero, sub_zero]
      have harg : ∀ j : ι, |Real.sqrt (2 * g) * a j * z| ≤ u₀ := by
        intro j
        rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
        calc Real.sqrt (2 * g) * |a j| * |z| ≤ Real.sqrt (2 * g) * α * M := by
              have h1 := mul_le_mul_of_nonneg_left (ha_le j) (Real.sqrt_nonneg (2 * g))
              exact mul_le_mul h1 hz_le (abs_nonneg z) (by positivity)
          _ = u₀ := by
              dsimp [M]; have hs : Real.sqrt (2 * g) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
              field_simp [hα.ne', hs]
      have hcos_pos : ∀ j : ι, 0 < Real.cos (Real.sqrt (2 * g) * a j * z) := fun j =>
        Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_le_of_lt (harg j) hu₀_lt))
      have hfac_ge : ∀ j : ι,
          Real.exp (-((Real.sqrt (2 * g) * a j * z) ^ 2) / 2 -
            c₀ * (Real.sqrt (2 * g) * a j * z) ^ 4) ≤
          Real.cos (Real.sqrt (2 * g) * a j * z) := by
        intro j
        have hlog := hc₀_bd _ (harg j)
        have hle : -((Real.sqrt (2 * g) * a j * z) ^ 2) / 2 -
            c₀ * (Real.sqrt (2 * g) * a j * z) ^ 4 ≤
            Real.log (Real.cos (Real.sqrt (2 * g) * a j * z)) := by linarith
        calc Real.exp (-((Real.sqrt (2 * g) * a j * z) ^ 2) / 2 -
              c₀ * (Real.sqrt (2 * g) * a j * z) ^ 4)
            ≤ Real.exp (Real.log (Real.cos (Real.sqrt (2 * g) * a j * z))) := Real.exp_le_exp.mpr hle
          _ = Real.cos (Real.sqrt (2 * g) * a j * z) := Real.exp_log (hcos_pos j)
      have hprod_ge := Finset.prod_le_prod (s := Finset.univ) (fun j _ => (Real.exp_pos _).le) (fun j _ => hfac_ge j)
      rw [← Real.exp_sum] at hprod_ge
      have hsum_eq : ∑ j : ι, (-((Real.sqrt (2 * g) * a j * z) ^ 2) / 2 -
            c₀ * (Real.sqrt (2 * g) * a j * z) ^ 4) =
          -(g * v * z ^ 2) - c₀ * (2 * g) ^ 2 * (∑ j : ι, a j ^ 4) * z ^ 4 := by
        rw [Finset.sum_sub_distrib]
        have hsq2 : Real.sqrt (2 * g) ^ 2 = 2 * g := Real.sq_sqrt (by linarith)
        have hsq4 : Real.sqrt (2 * g) ^ 4 = (2 * g) ^ 2 := by
          calc Real.sqrt (2 * g) ^ 4 = (Real.sqrt (2 * g) ^ 2) ^ 2 := by ring
            _ = (2 * g) ^ 2 := by rw [hsq2]
        have h1 : ∑ j : ι, -((Real.sqrt (2 * g) * a j * z) ^ 2) / 2 = -(g * v * z ^ 2) := by
          unfold v pow_sum
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, mul_pow, hsq2]; ring
        have h2 : ∑ j : ι, c₀ * (Real.sqrt (2 * g) * a j * z) ^ 4 =
            c₀ * (2 * g) ^ 2 * (∑ j : ι, a j ^ 4) * z ^ 4 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, mul_pow, hsq4]; ring
        rw [h1, h2]
      rw [hsum_eq] at hprod_ge
      have hstep : Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4) ≤
          Real.exp (-(g * v * z ^ 2) - c₀ * (2 * g) ^ 2 * (∑ j : ι, a j ^ 4) * z ^ 4) := by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hlin := Real.add_one_le_exp (-(c₀ * (2 * g) ^ 2 * (∑ j : ι, a j ^ 4) * z ^ 4))
        have hmono : c₀ * (2 * g) ^ 2 * (∑ j : ι, a j ^ 4) * z ^ 4 ≤
            c₀ * (2 * g) ^ 2 * (α ^ 2 * v) * z ^ 4 := by
          have := mul_le_mul_of_nonneg_left hs4_le (by positivity : 0 ≤ c₀ * (2 * g) ^ 2)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        linarith
      exact hstep.trans hprod_ge
  have hint_e : Integrable (fun z : ℝ => Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z) := by
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (stdNormalPdf_pos z)]
    exact mul_le_of_le_one_left (stdNormalPdf_nonneg z)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hint_z4 : Integrable (fun z : ℝ => z ^ 4 * Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z) := by
    refine (integrable_pow_mul_stdNormalPdf 4).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 4),
      abs_of_pos (Real.exp_pos _), abs_of_pos (stdNormalPdf_pos z)]
    have hexp1 : Real.exp (-(g * v * z ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc z ^ 4 * Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z
        ≤ z ^ 4 * 1 * stdNormalPdf z := by
          apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
          exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = z ^ 4 * stdNormalPdf z := by ring
  have hint_ind : Integrable (fun z : ℝ =>
      Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) := by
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
    rw [hrew]; exact integrable_stdNormalPdf.indicator hmeas
  have hint_12 : Integrable (fun z : ℝ =>
      Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z -
        (c₀ * (2 * g) ^ 2 * α ^ 2 * v) * (z ^ 4 * Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z)) :=
    hint_e.sub (hint_z4.const_mul (c₀ * (2 * g) ^ 2 * α ^ 2 * v))
  have hint_lhs : Integrable (fun z : ℝ =>
      (Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4) -
        2 * Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z) :=
    (hint_12.sub (hint_ind.const_mul 2)).congr (Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply]; ring)
  have hint_rhs : Integrable (fun z : ℝ =>
      (∏ j : ι, Real.cos (Real.sqrt (2 * g) * a j * z)) * stdNormalPdf z) := by
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z), Finset.abs_prod]
    apply mul_le_of_le_one_left (stdNormalPdf_nonneg z)
    calc ∏ j : ι, |Real.cos (Real.sqrt (2 * g) * a j * z)| ≤ ∏ _j : ι, (1 : ℝ) :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => Real.abs_cos_le_one _)
      _ = 1 := Finset.prod_const_one
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  have hlhs_eval :
      ∫ z : ℝ, (Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4) -
          2 * Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z =
      1 / Real.sqrt (1 + 2 * g * v) -
        3 * c₀ * α ^ 2 * (2 * g) ^ 2 * (v / ((1 + 2 * g * v) ^ 2 * Real.sqrt (1 + 2 * g * v))) -
        2 * erfc (u₀ / (2 * α * Real.sqrt g)) := by
    have hsplit : (fun z : ℝ =>
        (Real.exp (-(g * v * z ^ 2)) * (1 - c₀ * (2 * g) ^ 2 * α ^ 2 * v * z ^ 4) -
          2 * Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z) =
        fun z => (Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z -
          (c₀ * (2 * g) ^ 2 * α ^ 2 * v) * (z ^ 4 * Real.exp (-(g * v * z ^ 2)) * stdNormalPdf z)) -
          2 * (Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) :=
      funext fun z => by ring
    rw [hsplit, integral_sub hint_12 (hint_ind.const_mul 2),
      integral_sub hint_e (hint_z4.const_mul _), integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_sq_mul_stdNormalPdf (mul_nonneg hg.le hv_nn),
      integral_pow4_exp_neg_mul_sq_mul_stdNormalPdf (mul_nonneg hg.le hv_nn),
      integral_indicator_abs_gt_stdNormalPdf hM, two_mul_stdNormalTail]
    have hM_arg : M / Real.sqrt 2 = u₀ / (2 * α * Real.sqrt g) := by
      dsimp [M]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) g]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsg : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hα.ne', hsg, hs2_ne]; nlinarith [hs2]
    rw [hM_arg]
    have h2gv : 2 * (g * v) = 2 * g * v := by ring
    rw [h2gv]; ring
  rw [hlhs_eval] at hint_mono
  have h1 : 1 / Real.sqrt (1 + 2 * g * V_hi) ≤ 1 / Real.sqrt (1 + 2 * g * v) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith))
  have h2 := unimodal_v_div_pow52 hg hVlo0 hVlo hVhi
  have hcoef_nn : 0 ≤ 3 * c₀ * α ^ 2 * (2 * g) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hcoef_nn
  linarith

/-- Specialization of `exp_y_lower` to the canonical parameter `u₀ = 5 / 4` of Proposition 5.6(1)
and `exp_gy2_bounds_arb`. -/
theorem exp_y_lower_u0 (a : ι → ℝ) {g α V_lo V_hi : ℝ}
    (hg : 0 < g) (hα : 0 < α) (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (ha_le : ∀ j, |a j| ≤ α) :
    let u₀ : ℝ := 5 / 4
    let c₀ := (-Real.log (Real.cos u₀) - u₀ ^ 2 / 2) / u₀ ^ 4
    let v_pk := min V_hi (max V_lo (1 / (3 * g)))
    let h_max := v_pk / ((1 + 2 * g * v_pk) ^ 2 * Real.sqrt (1 + 2 * g * v_pk))
    1 / Real.sqrt (1 + 2 * g * V_hi) - 3 * c₀ * α ^ 2 * (2 * g) ^ 2 * h_max -
      2 * erfc (u₀ / (2 * α * Real.sqrt g)) ≤
      E (fun z => Real.exp (-(g * radSum a z ^ 2))) :=
  exp_y_lower a hg hα (by norm_num) (by linarith [Real.pi_gt_three]) hVlo0 hVlo hVhi ha_le

/-- Exact `α = 0` branch of `exp_y` (Proposition 5.6(1)): `Y ≡ 0`, `v = 0`, `E[exp(-g Y²)] = 1`. -/
theorem exp_y_zero_alpha (a : ι → ℝ) {g V_lo V_hi : ℝ}
    (hg : 0 < g) (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (ha0 : ∀ j, |a j| ≤ 0) :
    1 / Real.sqrt (1 + 2 * g * V_hi) ≤ E (fun z => Real.exp (-(g * radSum a z ^ 2))) ∧
    E (fun z => Real.exp (-(g * radSum a z ^ 2))) ≤ 1 / Real.sqrt (1 + 2 * g * V_lo) := by
  have haj : ∀ j : ι, a j = 0 := fun j => abs_eq_zero.mp (le_antisymm (ha0 j) (abs_nonneg _))
  have hY0 : ∀ z, radSum a z = 0 := fun z => by
    unfold radSum; exact Finset.sum_eq_zero fun j _ => by rw [haj j, zero_mul]
  have hv0 : pow_sum a 2 = 0 := by
    unfold pow_sum; exact Finset.sum_eq_zero fun j _ => by rw [haj j]; norm_num
  have hE1 : E (fun z => Real.exp (-(g * radSum a z ^ 2))) = 1 := by
    have : (fun z => Real.exp (-(g * radSum a z ^ 2))) = fun _ => (1 : ℝ) := by
      funext z; rw [hY0 z]; simp
    rw [this, E_const]
  have hVlo_eq : V_lo = 0 := le_antisymm (by linarith) hVlo0
  have hVhi_nn : 0 ≤ V_hi := by linarith
  rw [hE1, hVlo_eq]
  constructor
  · rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 2 * g * V_hi) := Real.sqrt_le_sqrt (by nlinarith)
  · simp

end ExpY

/-! ## Part 2: Self-Adjoint `erf(β₀ Y)` Regression Cut (`erf_lin`) -/

section ErfLin

/-- **Frullani Scale-Shift Bound (Proposition 5.6(2)(i)):**
`‖erf(β_{r,v} Y) - erf(β_* Y)‖₂ ≤ erfShiftBound β₀ r_lo r_hi V_lo V_hi α`. -/
theorem erf_shift_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {β₀ r_lo r r_hi V_lo V_hi α : ℝ}
    (hβ₀ : 0 < β₀) (hrlo0 : 0 < r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum a 2) (hVhi : pow_sum a 2 ≤ V_hi)
    (hα : 0 < α) (ha_le : ∀ j, |a j| ≤ α) :
    let Y := radSum a
    let β_rv := Real.sqrt (gammaSq β₀ r (pow_sum a 2))
    let β_st := betaStar β₀ r_lo r_hi V_lo V_hi
    Real.sqrt (E (fun x => (erf (β_rv * Y x) - erf (β_st * Y x)) ^ 2)) ≤
      erfShiftBound β₀ r_lo r_hi V_lo V_hi α := by
  intro Y β_rv β_st
  set g_min2 := gammaSq β₀ r_lo V_hi
  set g_max2 := gammaSq β₀ r_hi V_lo
  set g_rv2 := gammaSq β₀ r (pow_sum a 2)
  have hgmin : 0 < g_min2 := gammaSq_pos hβ₀ hrlo0 (lt_of_le_of_lt (hrlo.trans hrhi) hrhi1) (hVlo0.trans (hVlo.trans hVhi))
  have hgmax : 0 < g_max2 := gammaSq_pos hβ₀ (hrlo0.trans_le (hrlo.trans hrhi)) hrhi1 hVlo0
  have hgrv : 0 < g_rv2 := gammaSq_pos hβ₀ (hrlo0.trans_le hrlo) (lt_of_le_of_lt hrhi hrhi1) (pow_sum_two_nonneg a)
  have hgrv_lo : g_min2 ≤ g_rv2 := gammaSq_mono hβ₀ hrlo0 hrlo (lt_of_le_of_lt hrhi hrhi1) (pow_sum_two_nonneg a) hVhi
  have hgrv_hi : g_rv2 ≤ g_max2 := gammaSq_mono hβ₀ (hrlo0.trans_le hrlo) hrhi hrhi1 hVlo0 hVlo
  have hβrv_pos : 0 < β_rv := Real.sqrt_pos.mpr hgrv
  have hβst_pos : 0 < β_st := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos hgmin hgmax))
  have hβrv2 : β_rv ^ 2 = g_rv2 := Real.sq_sqrt hgrv.le
  have hβst2 : β_st ^ 2 = Real.sqrt (g_min2 * g_max2) := Real.sq_sqrt (Real.sqrt_nonneg _)
  set p : ℝ := 1 / (4 * g_rv2)
  set q : ℝ := 1 / (4 * β_st ^ 2)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hdiff_eq : ∀ x : ι → Bool,
      erf (β_rv * Y x) - erf (β_st * Y x) =
        ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (Real.sin (w * Y x) / w) * (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) := by
    intro x
    rw [erf_eq_fourier_integral hβrv_pos, erf_eq_fourier_integral hβst_pos]
    have h1 : ∀ γ : ℝ, 0 < γ →
        IntegrableOn (fun w : ℝ => (Real.sin (w * Y x) / w) * Real.exp (-(w ^ 2) / (4 * γ ^ 2))) (Ioi (0 : ℝ)) volume := by
      intro γ hγ
      have hb : 0 < 1 / (4 * γ ^ 2) := by positivity
      refine IntegrableOn.congr_fun (integrableOn_sin_div_mul_exp hb (Y x)) (fun w _ => ?_) measurableSet_Ioi
      have harg : -(1 / (4 * γ ^ 2)) * w ^ 2 = -(w ^ 2) / (4 * γ ^ 2) := by ring
      rw [harg]
    rw [← mul_sub, ← integral_sub (h1 β_rv hβrv_pos) (h1 β_st hβst_pos), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    have hp_eq : -(w ^ 2) / (4 * β_rv ^ 2) = -p * w ^ 2 := by rw [hβrv2]; dsimp [p]; ring
    have hq_eq : -(w ^ 2) / (4 * β_st ^ 2) = -q * w ^ 2 := by dsimp [q]; ring
    rw [hp_eq, hq_eq]; ring
  let F : ℝ → (ι → Bool) → ℝ := fun w x =>
    (2 / Real.pi) * (Real.sin (w * Y x) / w) * (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2))
  have hF_int : ∀ x : ι → Bool, IntegrableOn (fun w => F w x) (Ioi (0 : ℝ)) volume := by
    intro x
    refine ((integrableOn_frullani_gaussian hp hq).abs.const_mul (2 / Real.pi)).mono'
      (ContinuousOn.aestronglyMeasurable (fun w hw =>
        (((Continuous.continuousAt (by fun_prop)).mul
          ((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw))).mul
          (Continuous.continuousAt (by fun_prop))).continuousWithinAt) measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw0 : 0 < w := hw
    dsimp [F]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
      abs_div, abs_of_pos hw0]
    have heq : |((Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w)| =
        |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w := by rw [abs_div, abs_of_pos hw0]
    rw [heq]
    have hsin1 : |Real.sin (w * Y x)| ≤ 1 := Real.abs_sin_le_one _
    calc (2 / Real.pi) * (|Real.sin (w * Y x)| / w) * |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)|
        ≤ (2 / Real.pi) * (1 / w) * |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| := by gcongr
      _ = (2 / Real.pi) * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by ring
  have hF_norm_eq : ∀ w : ℝ, 0 < w →
      Real.sqrt (E (fun x => F w x ^ 2)) =
        (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
          (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by
    intro w hw
    have hsq : (fun x => F w x ^ 2) = fun x =>
        ((2 / Real.pi) * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w)) ^ 2 *
          Real.sin (w * Y x) ^ 2 := by
      funext x; dsimp [F]
      have habs : |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| ^ 2 =
          (Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) ^ 2 := sq_abs _
      simp only [mul_pow, div_pow, habs]; ring
    rw [hsq, E_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have hsin_norm_le1 : ∀ w : ℝ, Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) ≤ 1 := fun w => by
    have hE1 : E (fun x => Real.sin (w * Y x) ^ 2) ≤ 1 := by
      calc E (fun x => Real.sin (w * Y x) ^ 2) ≤ E (fun _ : ι → Bool => (1 : ℝ)) :=
            E_mono fun x => Real.sin_sq_le_one _
        _ = 1 := E_const 1
    calc Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hE1
      _ = 1 := Real.sqrt_one
  have hcont_sin : Continuous (fun w : ℝ => Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2))) := by
    unfold E; fun_prop
  have hN_int : IntegrableOn (fun w => Real.sqrt (E (fun x => F w x ^ 2))) (Ioi (0 : ℝ)) volume := by
    refine IntegrableOn.congr_fun ?_ (fun w hw => (hF_norm_eq w hw).symm) measurableSet_Ioi
    refine ((integrableOn_frullani_gaussian hp hq).abs.const_mul (2 / Real.pi)).mono'
      (ContinuousOn.aestronglyMeasurable (fun w hw =>
        (((continuousAt_const.mul hcont_sin.continuousAt).mul
          ((Continuous.continuousAt (by fun_prop)).div continuousAt_id (ne_of_gt hw)))).continuousWithinAt)
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
    have hw0 : 0 < w := hw
    have hnn : 0 ≤ (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
        (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have heq : |((Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)) / w)| =
        |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w := by rw [abs_div, abs_of_pos hw0]
    rw [heq]
    have h1 := hsin_norm_le1 w
    calc (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
          (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w)
        ≤ (2 / Real.pi) * 1 * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by gcongr
      _ = (2 / Real.pi) * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by ring
  have hmink : Real.sqrt (E (fun x => (erf (β_rv * Y x) - erf (β_st * Y x)) ^ 2)) ≤
      ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
        (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by
    have h1 := sqrt_E_integral_sq_le hF_int hN_int
    have hrew_l : (fun x => (erf (β_rv * Y x) - erf (β_st * Y x)) ^ 2) =
        fun x => (∫ w in Ioi (0 : ℝ), F w x) ^ 2 := funext fun x => by rw [hdiff_eq x]
    rw [hrew_l]
    refine h1.trans (le_of_eq ?_)
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw => hF_norm_eq w hw
  have hN_int' : IntegrableOn (fun w : ℝ =>
      (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
        (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w)) (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun hN_int (fun w hw => hF_norm_eq w hw) measurableSet_Ioi
  have hlog_qp : |Real.log (q / p)| ≤ (1 / 2) * Real.log (g_max2 / g_min2) := by
    have hqp_eq : q / p = g_rv2 / β_st ^ 2 := by
      dsimp [p, q]; field_simp [hgrv.ne', (pow_pos hβst_pos 2).ne']
    rw [hqp_eq, hβst2]
    have hprod_pos : 0 < g_min2 * g_max2 := mul_pos hgmin hgmax
    have hsq_pos : 0 < Real.sqrt (g_min2 * g_max2) := Real.sqrt_pos.mpr hprod_pos
    have hrat_hi : g_rv2 / Real.sqrt (g_min2 * g_max2) ≤ Real.sqrt (g_max2 / g_min2) := by
      rw [div_le_iff₀ hsq_pos, ← Real.sqrt_mul (div_nonneg hgmax.le hgmin.le)]
      have harg : g_max2 / g_min2 * (g_min2 * g_max2) = g_max2 ^ 2 := by field_simp [hgmin.ne']
      rw [harg, Real.sqrt_sq hgmax.le]
      exact hgrv_hi
    have hrat_lo : Real.sqrt (g_min2 / g_max2) ≤ g_rv2 / Real.sqrt (g_min2 * g_max2) := by
      rw [le_div_iff₀ hsq_pos, ← Real.sqrt_mul (div_nonneg hgmin.le hgmax.le)]
      have harg : g_min2 / g_max2 * (g_min2 * g_max2) = g_min2 ^ 2 := by field_simp [hgmax.ne']
      rw [harg, Real.sqrt_sq hgmin.le]
      exact hgrv_lo
    have hlog_ub : Real.log (g_rv2 / Real.sqrt (g_min2 * g_max2)) ≤ (1 / 2) * Real.log (g_max2 / g_min2) := by
      have h1 := Real.log_le_log (div_pos hgrv hsq_pos) hrat_hi
      rw [Real.log_sqrt (div_nonneg hgmax.le hgmin.le)] at h1
      linarith
    have hlog_lb : -((1 / 2) * Real.log (g_max2 / g_min2)) ≤ Real.log (g_rv2 / Real.sqrt (g_min2 * g_max2)) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (div_pos hgmin hgmax)) hrat_lo
      rw [Real.log_sqrt (div_nonneg hgmin.le hgmax.le), ← inv_div g_max2 g_min2, Real.log_inv] at h1
      linarith
    exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩
  have hfrull_int : IntegrableOn (fun w : ℝ => |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w)
      (Ioi (0 : ℝ)) volume := by
    refine IntegrableOn.congr_fun (integrableOn_frullani_gaussian hp hq).abs (fun w hw => ?_) measurableSet_Ioi
    have hw0 : 0 < w := hw
    rw [abs_div, abs_of_pos hw0]
  unfold erfShiftBound
  apply le_min
  · -- Branch 1: `erfShiftPlain`.
    refine hmink.trans ?_
    calc ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
            (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w)
        ≤ ∫ w in Ioi (0 : ℝ), (2 / Real.pi) * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by
          refine setIntegral_mono_on hN_int' (hfrull_int.const_mul (2 / Real.pi)) measurableSet_Ioi fun w hw => ?_
          have hw0 : 0 < w := hw
          have h1 := hsin_norm_le1 w
          calc (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
                (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w)
              ≤ (2 / Real.pi) * 1 * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by gcongr
            _ = (2 / Real.pi) * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by ring
      _ = (2 / Real.pi) * ((1 / 2) * |Real.log (q / p)|) := by
          rw [integral_const_mul, frullani_gaussian hp hq]
      _ ≤ (2 / Real.pi) * ((1 / 2) * ((1 / 2) * Real.log (g_max2 / g_min2))) := by gcongr
      _ = erfShiftPlain β₀ r_lo r_hi V_lo V_hi := by unfold erfShiftPlain; dsimp [g_max2, g_min2]; ring
  · -- Branch 2: `erfShiftRefined`.
    refine hmink.trans ?_
    set Ω_s : ℝ := Real.pi / (4 * α)
    set A0 : ℝ := 1 / (4 * g_max2)
    have hΩs : 0 < Ω_s := by positivity
    have hA0 : 0 < A0 := by positivity
    have hA0_le_p : A0 ≤ p := by
      dsimp [A0, p]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hA0_le_q : A0 ≤ q := by
      dsimp [A0, q]; rw [hβst2]
      have hle : Real.sqrt (g_min2 * g_max2) ≤ g_max2 := by
        calc Real.sqrt (g_min2 * g_max2) ≤ Real.sqrt (g_max2 * g_max2) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hgrv_lo.trans hgrv_hi) hgmax.le)
          _ = g_max2 := Real.sqrt_mul_self hgmax.le
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsin_small : ∀ w : ℝ, 0 < w → w ≤ Ω_s →
        Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) ≤ 1 / Real.sqrt 2 := by
      intro w hw0 hw_le
      have hcos_nn : 0 ≤ E (fun x => Real.cos (2 * w * Y x)) := by
        rw [E_cos_radSum a (2 * w)]
        refine Finset.prod_nonneg fun j _ => ?_
        have harg : |2 * w * a j| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hw0]
          calc 2 * w * |a j| ≤ 2 * Ω_s * α := by
                have h1 := mul_le_mul_of_nonneg_left hw_le (by norm_num : (0 : ℝ) ≤ 2)
                exact mul_le_mul h1 (ha_le j) (abs_nonneg _) (by positivity)
            _ = Real.pi / 2 := by dsimp [Ω_s]; field_simp [hα.ne']; ring
        exact Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
      have hsin_eq : E (fun x => Real.sin (w * Y x) ^ 2) =
          (1 - E (fun x => Real.cos (2 * w * Y x))) / 2 := by
        have hrew : (fun x : ι → Bool => Real.sin (w * Y x) ^ 2) =
            fun x => (1 / 2 : ℝ) + (-(1 / 2 : ℝ)) * Real.cos (2 * w * Y x) := by
          funext x
          have hsc := Real.sin_sq_add_cos_sq (w * Y x)
          have h2 : 2 * w * Y x = 2 * (w * Y x) := by ring
          rw [h2, Real.cos_two_mul']; linarith
        rw [hrew, E_add, E_const, E_smul]; ring
      have hE_le : E (fun x => Real.sin (w * Y x) ^ 2) ≤ 1 / 2 := by linarith
      calc Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hE_le
        _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have htail_ind_int : IntegrableOn
        (Set.indicator (Ioi Ω_s) (fun w : ℝ => Real.exp (-A0 * w ^ 2) / w)) (Ioi (0 : ℝ)) volume := by
      have hint_Ω : IntegrableOn (fun w : ℝ => Real.exp (-A0 * w ^ 2) / w) (Ioi Ω_s) volume := by
        refine ((integrable_exp_neg_mul_sq hA0).const_mul (1 / Ω_s)).integrableOn.mono'
          (ContinuousOn.aestronglyMeasurable (fun w hw =>
            ((Continuous.continuousAt (by fun_prop)).div continuousAt_id
              (ne_of_gt (lt_trans hΩs hw))).continuousWithinAt) measurableSet_Ioi)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun w hw => ?_))
        have hw_pos : 0 < w := lt_trans hΩs hw
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hw_pos), one_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hΩs hw.out.le) (Real.exp_pos _).le
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Ioi]
      have hsub : Ioi Ω_s ∩ Ioi (0 : ℝ) = Ioi Ω_s := Set.inter_eq_left.mpr fun w hw => lt_trans hΩs hw
      rw [hsub]; exact hint_Ω
    have hpt : ∀ w ∈ Ioi (0 : ℝ),
        (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
          (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) ≤
        ((2 / Real.pi) * (1 / Real.sqrt 2)) * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) +
        ((2 / Real.pi) * (1 - 1 / Real.sqrt 2)) *
          Set.indicator (Ioi Ω_s) (fun w : ℝ => Real.exp (-A0 * w ^ 2) / w) w := by
      intro w hw
      have hw0 : 0 < w := hw
      have h1m_nn : 0 ≤ 1 - 1 / Real.sqrt 2 := by
        have : 1 ≤ Real.sqrt 2 := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
        linarith [div_le_one_of_le₀ this (Real.sqrt_nonneg 2)]
      by_cases hle : w ≤ Ω_s
      · rw [Set.indicator_of_notMem (show w ∉ Ioi Ω_s from not_lt.mpr hle), mul_zero, add_zero]
        have hs := hsin_small w hw0 hle
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
      · have hgt : Ω_s < w := lt_of_not_ge hle
        rw [Set.indicator_of_mem (show w ∈ Ioi Ω_s from hgt)]
        have hs1 := hsin_norm_le1 w
        have hdiff_le : |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| ≤ Real.exp (-A0 * w ^ 2) := by
          have hp_le : Real.exp (-p * w ^ 2) ≤ Real.exp (-A0 * w ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])
          have hq_le : Real.exp (-q * w ^ 2) ≤ Real.exp (-A0 * w ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg w])
          exact abs_le.mpr ⟨by linarith [Real.exp_pos (-p * w ^ 2)], by linarith [Real.exp_pos (-q * w ^ 2)]⟩
        have hdiv_le : |Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w ≤ Real.exp (-A0 * w ^ 2) / w :=
          div_le_div_of_nonneg_right hdiff_le hw0.le
        have h1 : (2 / Real.pi) * Real.sqrt (E (fun x => Real.sin (w * Y x) ^ 2)) *
              (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) ≤
            (2 / Real.pi) * 1 * (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) := by gcongr
        have h2 : ((2 / Real.pi) * (1 - 1 / Real.sqrt 2)) *
              (|Real.exp (-p * w ^ 2) - Real.exp (-q * w ^ 2)| / w) ≤
            ((2 / Real.pi) * (1 - 1 / Real.sqrt 2)) * (Real.exp (-A0 * w ^ 2) / w) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        linarith
    have hint_rhs1 := hfrull_int.const_mul ((2 / Real.pi) * (1 / Real.sqrt 2))
    have hint_rhs2 := htail_ind_int.const_mul ((2 / Real.pi) * (1 - 1 / Real.sqrt 2))
    have hmono := setIntegral_mono_on hN_int' (hint_rhs1.add hint_rhs2) measurableSet_Ioi hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul,
      frullani_gaussian hp hq, setIntegral_indicator measurableSet_Ioi] at hmono
    have hinter : Ioi (0 : ℝ) ∩ Ioi Ω_s = Ioi Ω_s := Set.inter_eq_right.mpr fun w hw => lt_trans hΩs hw
    rw [hinter] at hmono
    have htail_bd := integral_Ioi_exp_neg_div_w_le hA0 hΩs
    have h1m_nn : 0 ≤ 1 - 1 / Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      linarith [div_le_one_of_le₀ this (Real.sqrt_nonneg 2)]
    have ht1 : ((2 / Real.pi) * (1 / Real.sqrt 2)) * ((1 / 2) * |Real.log (q / p)|) ≤
        Real.log (g_max2 / g_min2) / (2 * Real.sqrt 2 * Real.pi) := by
      have h := mul_le_mul_of_nonneg_left hlog_qp (by positivity : 0 ≤ (2 / Real.pi) * (1 / Real.sqrt 2) * (1 / 2))
      have hl : (2 / Real.pi) * (1 / Real.sqrt 2) * (1 / 2) * |Real.log (q / p)| =
          ((2 / Real.pi) * (1 / Real.sqrt 2)) * ((1 / 2) * |Real.log (q / p)|) := by ring
      have hr : (2 / Real.pi) * (1 / Real.sqrt 2) * (1 / 2) * ((1 / 2) * Real.log (g_max2 / g_min2)) =
          Real.log (g_max2 / g_min2) / (2 * Real.sqrt 2 * Real.pi) := by ring
      linarith
    have ht2 : ((2 / Real.pi) * (1 - 1 / Real.sqrt 2)) *
          (∫ w in Ioi Ω_s, Real.exp (-A0 * w ^ 2) / w) ≤
        (1 - 1 / Real.sqrt 2) * (Real.exp (-(Ω_s ^ 2 / (4 * g_max2))) /
          (Real.pi * (Ω_s ^ 2 / (4 * g_max2)))) := by
      have h := mul_le_mul_of_nonneg_left htail_bd (by positivity : 0 ≤ (2 / Real.pi) * (1 - 1 / Real.sqrt 2))
      have harg : -A0 * Ω_s ^ 2 = -(Ω_s ^ 2 / (4 * g_max2)) := by dsimp [A0]; ring
      have hden : ((2 / Real.pi) * (1 - 1 / Real.sqrt 2)) *
            (Real.exp (-A0 * Ω_s ^ 2) / (2 * A0 * Ω_s ^ 2)) =
          (1 - 1 / Real.sqrt 2) * (Real.exp (-(Ω_s ^ 2 / (4 * g_max2))) /
            (Real.pi * (Ω_s ^ 2 / (4 * g_max2)))) := by
        rw [harg]; dsimp [A0]
        field_simp [Real.pi_pos.ne', hgmax.ne', hΩs.ne']
      linarith
    unfold erfShiftRefined
    dsimp only
    linarith

/-- **Headline `erf_lin` Bound (Proposition 5.6(2), `α > 0`, matching `erf_lin_err_arb`):**
For any `c : (ι → Bool) → ℝ` with `E[c²] ≤ 1 - B_lo`, any weights `wt : ι → ℝ` with
`V_lo ≤ ∑ wt_j² ≤ V_hi` and `|wt_j| ≤ α`, `Y = radSum wt`, `β_* = betaStar β₀ r_lo r_hi V_lo V_hi`,
and any contiguous panel partition `panels` of `[0, u₁ / α]`:
`|E[T_r c · erf(β₀ Y) - c · erf(β_* Y)]| ≤ √(1 - B_lo) · (E_shift + E_disc + E_tail)`. -/
theorem erf_lin_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℝ) (wt : ι → ℝ)
    {β₀ r_lo r r_hi B_lo V_lo V_hi α u₁ cA4_max KA KB : ℝ} {panels : List (ℝ × ℝ)}
    (hβ₀ : 0 < β₀) (hrlo0 : 0 < r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hc2 : E (fun x => c x ^ 2) ≤ 1 - B_lo)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum wt 2) (hVhi : pow_sum wt 2 ≤ V_hi)
    (hα : 0 < α) (hwt_le : ∀ j, |wt j| ≤ α)
    (hu₁_pos : 0 < u₁) (hu₁_cond : 0 < 1 - u₁ ^ 2 / 3)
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
    let Y := radSum wt
    let β_st := betaStar β₀ r_lo r_hi V_lo V_hi
    |E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x))| ≤
      Real.sqrt (1 - B_lo) *
        (erfShiftBound β₀ r_lo r_hi V_lo V_hi α +
         erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB panels +
         erfTailBound β₀ (u₁ / α)) := by
  intro Y β_st
  have hr0 : 0 < r := lt_of_lt_of_le hrlo0 hrlo
  have hr1 : r < 1 := lt_of_le_of_lt hrhi hrhi1
  set v : ℝ := pow_sum wt 2
  set ω : ℝ := 1 - r ^ 2
  set β_rv : ℝ := Real.sqrt (gammaSq β₀ r v)
  set Ω_cut : ℝ := u₁ / α
  have hΩ_pos : 0 < Ω_cut := div_pos hu₁_pos hα
  have hsa : E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x)) =
      E (fun x => c x * (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x))) := by
    have h1 : E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x)) =
        E (fun x => T r c x * erf (β₀ * Y x)) - E (fun x => c x * erf (β_st * Y x)) := by
      have hrew : (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x)) =
          fun x => T r c x * erf (β₀ * Y x) + (-1 : ℝ) * (c x * erf (β_st * Y x)) :=
        funext fun x => by ring
      rw [hrew, E_add, E_smul]; ring
    have h2 : E (fun x => c x * (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x))) =
        E (fun x => c x * T r (fun y => erf (β₀ * Y y)) x) - E (fun x => c x * erf (β_st * Y x)) := by
      have hrew : (fun x => c x * (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x))) =
          fun x => c x * T r (fun y => erf (β₀ * Y y)) x + (-1 : ℝ) * (c x * erf (β_st * Y x)) :=
        funext fun x => by ring
      rw [hrew, E_add, E_smul]; ring
    rw [h1, h2, E_T_mul_eq]
  rw [hsa]
  have hcs_bd : |E (fun x => c x * (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x)))| ≤
      Real.sqrt (1 - B_lo) *
        Real.sqrt (E (fun x => (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x)) ^ 2)) := by
    set d : (ι → Bool) → ℝ := fun x => T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x)
    have hc_nn : 0 ≤ E (fun x => c x ^ 2) := E_nonneg_of fun x => sq_nonneg _
    have hd_nn : 0 ≤ E (fun x => d x ^ 2) := E_nonneg_of fun x => sq_nonneg _
    have hsq : E (fun x => c x * d x) ^ 2 ≤ (Real.sqrt (E (fun x => c x ^ 2)) * Real.sqrt (E (fun x => d x ^ 2))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_nn, Real.sq_sqrt hd_nn]; exact E_mul_sq_le c d
    have habs : |E (fun x => c x * d x)| ≤ Real.sqrt (E (fun x => c x ^ 2)) * Real.sqrt (E (fun x => d x ^ 2)) := by
      rw [← sq_abs] at hsq
      have hrhs_nn : 0 ≤ Real.sqrt (E (fun x => c x ^ 2)) * Real.sqrt (E (fun x => d x ^ 2)) := by positivity
      nlinarith [abs_nonneg (E (fun x => c x * d x))]
    exact habs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc2) (Real.sqrt_nonneg _))
  refine hcs_bd.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  let G : ℝ → (ι → Bool) → ℝ := fun w x =>
    (2 / Real.pi) * (Real.exp (-(w ^ 2) / (4 * β₀ ^ 2)) / w) *
      (T r (fun y => Real.sin (w * Y y)) x - Real.exp (-(ω * v * w ^ 2 / 2)) * Real.sin (r * w * Y x))
  have hsplit_fun : (fun x => T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x)) =
      fun x => (erf (β_rv * Y x) - erf (β_st * Y x)) +
        ((∫ w in Ioc 0 Ω_cut, G w x) + (∫ w in Ioi Ω_cut, G w x)) := by
    funext x
    have hfour := T_erf_sub_erf_eq_integral wt hβ₀ hr0 hr1 x
    have hdom : Ioi (0 : ℝ) = Ioc 0 Ω_cut ∪ Ioi Ω_cut := (Set.Ioc_union_Ioi_eq_Ioi hΩ_pos.le).symm
    have hdisj : Disjoint (Ioc 0 Ω_cut) (Ioi Ω_cut) := Set.Ioc_disjoint_Ioi le_rfl
    have hG_int_x := integrableOn_erf_diff_integrand wt hβ₀ hr0 hr1 x
    have hint1 : IntegrableOn (fun w => G w x) (Ioc 0 Ω_cut) volume :=
      hG_int_x.mono_set Set.Ioc_subset_Ioi_self
    have hint2 : IntegrableOn (fun w => G w x) (Ioi Ω_cut) volume :=
      hG_int_x.mono_set (Set.Ioi_subset_Ioi hΩ_pos.le)
    have hint_split : ∫ w in Ioi (0 : ℝ), G w x =
        (∫ w in Ioc 0 Ω_cut, G w x) + (∫ w in Ioi Ω_cut, G w x) := by
      rw [hdom, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    dsimp [G, β_rv, ω, v, Y] at hfour hint_split ⊢
    linarith
  have htri : Real.sqrt (E (fun x => (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x)) ^ 2)) ≤
      Real.sqrt (E (fun x => (erf (β_rv * Y x) - erf (β_st * Y x)) ^ 2)) +
      Real.sqrt (E (fun x => (∫ w in Ioc 0 Ω_cut, G w x) ^ 2)) +
      Real.sqrt (E (fun x => (∫ w in Ioi Ω_cut, G w x) ^ 2)) := by
    have hrew : (fun x => (T r (fun y => erf (β₀ * Y y)) x - erf (β_st * Y x)) ^ 2) =
        fun x => ((erf (β_rv * Y x) - erf (β_st * Y x)) +
          ((∫ w in Ioc 0 Ω_cut, G w x) + (∫ w in Ioi Ω_cut, G w x))) ^ 2 := by
      funext x; rw [congrFun hsplit_fun x]
    rw [hrew]
    have h1 := sqrt_E_add_sq_le (fun x => erf (β_rv * Y x) - erf (β_st * Y x))
      (fun x => (∫ w in Ioc 0 Ω_cut, G w x) + (∫ w in Ioi Ω_cut, G w x))
    have h2 := sqrt_E_add_sq_le (fun x => ∫ w in Ioc 0 Ω_cut, G w x)
      (fun x => ∫ w in Ioi Ω_cut, G w x)
    linarith
  have hshift := erf_shift_norm_le wt hβ₀ hrlo0 hrlo hrhi hrhi1 hVlo0 hVlo hVhi hα hwt_le
  have hdisc := erf_disc_norm_le wt hβ₀ hr0 hrhi hrhi1 hVlo0 hVlo hVhi hα hwt_le
    hu₁_pos hu₁_cond ha46 hy_lt1 hcA4 hKA0 hKA hKB0 hKB hpanels
  have htail := erf_tail_norm_le wt hβ₀ hr0 hr1 hΩ_pos
  linarith

/-- **Exact `α = 0` branch of `erf_lin` (Proposition 5.6(2) & `erf_lin_err_arb`):**
When `∀ j, |wt j| ≤ 0`, `Y ≡ 0`, so `erf(β₀ Y) = erf(β_* Y) = 0`, and the LHS is `0`
(which is trivially `≤ √(1 - B_lo) * (1 / √2) * erfShiftPlain`). -/
theorem erf_lin_bound_zero_alpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℝ) (wt : ι → ℝ)
    {β₀ r_lo r r_hi B_lo V_lo V_hi : ℝ}
    (hβ₀ : 0 < β₀) (hrlo0 : 0 < r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hrhi1 : r_hi < 1)
    (hVlo0 : 0 ≤ V_lo) (hVlo : V_lo ≤ pow_sum wt 2) (hVhi : pow_sum wt 2 ≤ V_hi)
    (hwt0 : ∀ j, |wt j| ≤ 0) :
    let Y := radSum wt
    let β_st := betaStar β₀ r_lo r_hi V_lo V_hi
    |E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x))| ≤
      Real.sqrt (1 - B_lo) * ((1 / Real.sqrt 2) * erfShiftPlain β₀ r_lo r_hi V_lo V_hi) := by
  intro Y β_st
  have hwtj : ∀ j : ι, wt j = 0 := fun j => abs_eq_zero.mp (le_antisymm (hwt0 j) (abs_nonneg _))
  have hY0 : ∀ x, Y x = 0 := fun x => by
    dsimp [Y, radSum]; exact Finset.sum_eq_zero fun j _ => by rw [hwtj j, zero_mul]
  have hlhs : E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x)) = 0 := by
    have : (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x)) = fun _ => (0 : ℝ) := by
      funext x; rw [hY0 x, mul_zero, mul_zero, erf_zero]; ring
    rw [this, E_const]
  rw [hlhs, abs_zero]
  have hgmin : 0 < gammaSq β₀ r_lo V_hi :=
    gammaSq_pos hβ₀ hrlo0 (lt_of_le_of_lt (hrlo.trans hrhi) hrhi1) (hVlo0.trans (hVlo.trans hVhi))
  have hgle : gammaSq β₀ r_lo V_hi ≤ gammaSq β₀ r_hi V_lo :=
    gammaSq_mono hβ₀ hrlo0 (hrlo.trans hrhi) hrhi1 hVlo0 (hVlo.trans hVhi)
  have hplain_nn : 0 ≤ erfShiftPlain β₀ r_lo r_hi V_lo V_hi := by
    unfold erfShiftPlain
    exact div_nonneg (Real.log_nonneg ((one_le_div hgmin).mpr hgle)) (by positivity)
  positivity

end ErfLin

end YuQ9.Tails


