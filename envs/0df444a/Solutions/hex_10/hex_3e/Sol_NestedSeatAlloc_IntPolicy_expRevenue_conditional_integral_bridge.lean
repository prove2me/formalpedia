-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.expRevenue_conditional_integral_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:39.489047+00:00
-- url     : https://prove2.me/submissions/be05b9c7-9b7e-42af-a1d6-d09fa643d1ea

import Mathlib
import Theorems.hex_a5.hex_66.Thm_NestedSeatAlloc_IntPolicy_expRevenue_eq_integral_condRevenue
import Theorems.hex_26.hex_eb.Thm_NestedSeatAlloc_IntPolicy_condRevenue_one_frozen_formula
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
set_option autoImplicit false
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ)
    (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p)
    (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    expRevenue P X f p (k + 1) s =
      ∫ y, condRevenue P X f p (k + 1) y s ∂Measure.map (X (k + 1)) P := by
  letI : IsProbabilityMeasure P := hM.isProb
  cases k with
  | zero =>
    simp only [zero_add]
    have hm : Measurable (fun y : ℝ => if s < y then f 1 * s else f 1 * y) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (measurable_const.mul measurable_id)
    calc
      expRevenue P X f p 1 s = ∫ ω, (if s < X 1 ω then f 1 * s else f 1 * X 1 ω) ∂P := by
        rfl
      _ = ∫ y, (if s < y then f 1 * s else f 1 * y) ∂Measure.map (X 1) P := by
        symm
        exact integral_map (hM.meas 1).aemeasurable hm.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact (condRevenue_one_frozen_formula P X f p hM.isProb y s).symm
  | succ k => exact expRevenue_eq_integral_condRevenue P X f p hM hp (k + 1) (by omega) s hs
