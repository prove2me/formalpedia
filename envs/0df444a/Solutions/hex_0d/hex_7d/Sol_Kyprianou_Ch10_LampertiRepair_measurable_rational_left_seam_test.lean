-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.measurable_rational_left_seam_test
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:11:52.919121+00:00
-- url     : https://prove2.me/submissions/e25ce923-fd1b-40c9-ae1e-9f497a88b959

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {E : Type*} [MeasurableSpace E]
    (a : E → ℝ≥0) (v : E → ℝ) (f : ℚ → E → ℝ)
    (ha : Measurable a) (hv : Measurable v) (hf : ∀ q, Measurable (f q)) :
    MeasurableSet {w | ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
      (a w : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
      Real.toNNReal (q : ℝ) < a w →
      dist (f q w) (v w) ≤ 1 / ((n : ℝ)+1)} := by
  have ha' : Measurable fun w => (a w : ℝ) := measurable_coe_nnreal_real.comp ha
  refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun m =>
    Measurable.forall fun q => Measurable.imp ?_ (Measurable.imp ?_ ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_lt (ha'.sub measurable_const) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const ha)
  · exact measurableSet_setOfPred.1 (measurableSet_le (continuous_dist.measurable.comp ((hf q).prodMk hv)) measurable_const)
