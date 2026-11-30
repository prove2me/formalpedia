-- Prove2me | solution 1 for Kyprianou.Ch05.rationalHitPayoffOfDelayedLimitsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:30:46.656748+00:00
-- url     : https://prove2.me/submissions/6921a8b8-45f9-412d-927a-05736b18af46

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_a9.hex_23.Thm_Kyprianou_Ch03_positiveHitInfDelayedClosedV1
import Theorems.hex_f7.hex_51.Thm_Kyprianou_Ch05_delayedOpenHitInfRationalV1
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
open MeasureTheory Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The canonical rational clock represents a positive-time discounted hitting
payoff whenever the reciprocal-delayed neighbourhood limits are exact. -/
theorem solution (f : ℝ≥0 → ℝ) (x : ℝ)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hl : ∀ j : ℕ,
      (⨆ n : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t | 1 / ((j : ℝ≥0) + 1) ≤ t ∧
          f t ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t | 1 / ((j : ℝ≥0) + 1) ≤ t ∧ f t = x})) :
    let A : ℝ≥0∞ := ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
      if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |f (Real.toNNReal q) - x| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤
    (if A = ⊤ then 0 else ENNReal.ofReal (Real.exp (-A.toReal))) =
      ⨆ t : Ioi (0 : ℝ≥0),
        if f t = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 := by
  classical
  let A : ℝ≥0∞ := ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
    if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
      |f (Real.toNNReal q) - x| < 1 / ((n : ℝ) + 1)
    then (Real.toNNReal q : ℝ≥0∞) else ⊤
  have he (j n : ℕ) :
      sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t |
        1 / ((j : ℝ≥0) + 1) ≤ t ∧ f t ∈
          Metric.thickening (1 / ((n : ℝ) + 1)) {x}}) =
      ⨅ q : ℚ, if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |f (Real.toNNReal q) - x| < 1 / ((n : ℝ) + 1)
        then (Real.toNNReal q : WithTop ℝ≥0) else ⊤ := by
    simpa only [Metric.thickening_singleton, Metric.mem_ball, Real.dist_eq] using
      Kyprianou.Ch05.delayedOpenHitInfRationalV1 f
        (Metric.thickening (1 / ((n : ℝ) + 1)) {x})
        Metric.isOpen_thickening (1 / ((j : ℝ≥0) + 1)) hr
  have hT : sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t |
      0 < t ∧ f t = x}) = A := by
    have h := Kyprianou.Ch03.positiveHitInfDelayedClosedV1 (fun t (_ : Unit) => f t) {x} ()
    simp only [Kyprianou.Ch03.firstHittingTime, mem_singleton_iff] at h
    rw [h]
    change _ = (⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ, if
      1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |f (Real.toNNReal q) - x| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : WithTop ℝ≥0) else ⊤)
    simp only [← he, hl]
  change (if A = ⊤ then 0 else ENNReal.ofReal (Real.exp (-A.toReal))) = _
  rw [Kyprianou.Ch05.discountedHitPayoffInfV1 f x, hT]
  rfl
