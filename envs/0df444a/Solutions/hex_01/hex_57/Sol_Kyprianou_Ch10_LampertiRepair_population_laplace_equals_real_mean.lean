-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_laplace_equals_real_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:06:38.079621+00:00
-- url     : https://prove2.me/submissions/e9ca18ca-cab7-4b79-9dd9-12470fcfd538

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x t q : Time) :
    laplace Y x t q = ENNReal.ofReal (∫ w, (expNegMass q (Y.process t w)).toReal ∂Y.law x) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let V (w : Ω) := expNegMass q (Y.process t w)
  have hy := Y.measurable_coordinate t
  have hm : Measurable V := by
    change Measurable (fun w => expNegMass q (Y.process t w))
    unfold expNegMass
    exact Measurable.ite (hy (measurableSet_singleton (⊤ : Mass))) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (hy.ennreal_toReal.const_mul (q : ℝ)).neg))
  have hb (w : Ω) : V w ≤ 1 := by
    change expNegMass q (Y.process t w) ≤ 1
    unfold expNegMass
    split_ifs
    · exact zero_le_one
    · apply ENNReal.ofReal_le_one.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
  have hFin : (∫⁻ w, V w ∂P) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : Mass) ∂P := lintegral_mono hb
      _ = 1 := by simp
  change (∫⁻ w, V w ∂P) = ENNReal.ofReal (∫ w, (V w).toReal ∂P)
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun w => (hb w).trans_lt ENNReal.one_lt_top),
    ENNReal.ofReal_toReal hFin]
