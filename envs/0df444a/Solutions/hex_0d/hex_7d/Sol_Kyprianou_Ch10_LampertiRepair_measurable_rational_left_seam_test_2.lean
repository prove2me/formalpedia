-- Prove2me | solution 2 for Kyprianou.Ch10.LampertiRepair.measurable_rational_left_seam_test
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:13.972902+00:00
-- url     : https://prove2.me/submissions/583b7c9e-1280-432f-b631-32ce83c8f1f4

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
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
