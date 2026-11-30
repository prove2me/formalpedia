-- Prove2me | solution 1 for Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:27:51.658037+00:00
-- url     : https://prove2.me/submissions/c74dc48c-3ff6-4068-bd2d-204078172d1e

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- All positive delayed open-neighbourhood hitting-time approximations use only countably many rational coordinates and are jointly measurable in the target level and path. -/
theorem solution :
    Measurable (fun p : ℝ × (ℝ≥0 → ℝ) =>
      ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
        if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
          |p.2 (Real.toNNReal q) - p.1| < 1 / ((n : ℝ) + 1)
        then (Real.toNNReal q : ℝ≥0∞) else ⊤) := by
  classical
  apply Measurable.iInf
  intro j
  apply Measurable.iSup
  intro n
  apply Measurable.iInf
  intro q
  let g : ℝ × (ℝ≥0 → ℝ) → ℝ := fun p => p.2 (Real.toNNReal q) - p.1
  have hg : Measurable g :=
    ((measurable_pi_apply (Real.toNNReal q)).comp measurable_snd).sub measurable_fst
  have h : Measurable (fun p => |g p|) := by
    simp only [abs_eq_max_neg]
    exact hg.max hg.neg
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_const.and (h.lt measurable_const)).setOf
