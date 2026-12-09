-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.discountedTimeMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:56:57.165516+00:00
-- url     : https://prove2.me/submissions/b4f75dfa-7cd2-4135-9b2d-4ce539865d91

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_3a.hex_5a.Thm_Renaud2019_Parisian_Bridges_positiveTimeWindowIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution (r : ℝ) (hr : 0 < r) (T : ℝ≥0∞) :
    ENNReal.ofReal r *
      (∫⁻ s : ℝ≥0, if (s:ℝ≥0∞) < T then ENNReal.ofReal (Real.exp (-r*(s:ℝ)))
        else 0 ∂positiveTimeLebesgue) = 1 - finiteDiscount r T := by
  classical
  by_cases hT : T = ⊤
  · rw [hT,finiteDiscount,if_pos rfl,tsub_zero]
    simp only [ENNReal.coe_lt_top, if_true]
    unfold positiveTimeLebesgue
    have hm : Measurable (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-r*(s:ℝ)))) :=
      (measurable_const.mul measurable_subtype_coe).exp.ennreal_ofReal
    rw [lintegral_map hm measurable_real_toNNReal]
    have hC : (∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-r*(s.toNNReal:ℝ)))) =
      ∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-r*s)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      rw [Real.coe_toNNReal _ hs]
    rw [hC]
    have hI : (∫⁻ s in Ici (0:ℝ), ENNReal.ofReal (Real.exp (-r*s))) =
        ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r*s)) := by
      exact setLIntegral_congr (Ioi_ae_eq_Ici (μ := volume)).symm
    rw [hI,← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0)
      (Eventually.of_forall (fun s => Real.exp_nonneg (-r*s))), integral_exp_mul_Ioi (neg_neg_of_pos hr)]
    rw [← ENNReal.ofReal_mul hr.le]
    simp [hr.ne',neg_div]
  · let t := T.toNNReal
    have ht : (t:ℝ≥0∞) = T := ENNReal.coe_toNNReal hT
    have hfi : IntegrableOn (fun s : ℝ => Real.exp (-r*(s.toNNReal:ℝ))) (Ioo (0:ℝ) (t:ℝ)) := by
      have hR : Continuous (fun s : ℝ => (s.toNNReal:ℝ)) :=
        continuous_subtype_val.comp continuous_real_toNNReal
      have hC : Continuous (fun s : ℝ => Real.exp (-r*(s.toNNReal:ℝ))) :=
        Real.continuous_exp.comp (continuous_const.mul hR)
      exact hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hI := Bridges.positiveTimeWindowIntegral t (fun s => Real.exp (-r*(s:ℝ)))
      ((measurable_const.mul measurable_subtype_coe).exp) hfi (fun s => Real.exp_nonneg _)
    have hF : (∫ s in (0:ℝ)..(t:ℝ), Real.exp (-r*(s.toNNReal:ℝ))) =
        ∫ s in (0:ℝ)..(t:ℝ), Real.exp (-r*s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.coe_nonneg] at hs
      dsimp only
      rw [Real.coe_toNNReal _ hs.1]
    simp_rw [← ht, ENNReal.coe_lt_coe]
    have HFTC : (∫ s in (0:ℝ)..(t:ℝ), Real.exp (-r*s)) =
        (Real.exp (-r*(t:ℝ))-Real.exp (-r*0))/(-r) := by
      rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr.ne'), integral_exp]
      simp only [smul_eq_mul,div_eq_mul_inv]
      ring
    rw [hI,hF,finiteDiscount,if_neg ENNReal.coe_ne_top,ENNReal.coe_toReal,
      HFTC,← ENNReal.ofReal_mul hr.le]
    have hh : r*((Real.exp (-r*(t:ℝ))-Real.exp (-r*0))/(-r)) =
        1-Real.exp (-r*(t:ℝ)) := by
      simp only [mul_zero,Real.exp_zero]
      field_simp [hr.ne']
      <;> ring
    rw [hh, ENNReal.ofReal_sub _ (Real.exp_nonneg _),ENNReal.ofReal_one]
