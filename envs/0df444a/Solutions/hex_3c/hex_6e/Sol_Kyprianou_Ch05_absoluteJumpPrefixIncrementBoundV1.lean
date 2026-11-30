-- Prove2me | solution 1 for Kyprianou.Ch05.absoluteJumpPrefixIncrementBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:44.989975+00:00
-- url     : https://prove2.me/submissions/b0c4261a-93c5-4305-8d64-38e2469d570d

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Absolute prefix sum controls signed prefix increments. -/
theorem solution
    {ι : Type} [LinearOrder ι] (j : ι → ℝ)
    (hj : Summable (fun i => |j i|))
    (u v : ι) (huv : u ≤ v) :
    |(∑' i, if i ≤ v then j i else 0) -
      (∑' i, if i ≤ u then j i else 0)| ≤
      (∑' i, if i ≤ v then |j i| else 0) -
      (∑' i, if i ≤ u then |j i| else 0) := by
  classical
  have hs (t : ι) : Summable (fun i => if i ≤ t then j i else 0) := by
    apply Summable.of_norm
    apply hj.of_nonneg_of_le (fun i => norm_nonneg _)
    intro i
    by_cases hi : i ≤ t <;> simp [hi, Real.norm_eq_abs]
  have ha (t : ι) : Summable (fun i => if i ≤ t then |j i| else 0) :=
    hj.of_nonneg_of_le (fun i => by split <;> positivity)
      (fun i => by split <;> simp [abs_nonneg])
  rw [← (hs v).tsum_sub (hs u), ← (ha v).tsum_sub (ha u)]
  calc
    |(∑' i, ((if i ≤ v then j i else 0) - (if i ≤ u then j i else 0)))|
        ≤ ∑' i, |(if i ≤ v then j i else 0) - (if i ≤ u then j i else 0)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm ((hs v).sub (hs u)).norm
    _ = ∑' i, ((if i ≤ v then |j i| else 0) -
        (if i ≤ u then |j i| else 0)) := by
      apply tsum_congr
      intro i
      by_cases hi : i ≤ u
      · simp [hi, hi.trans huv]
      · by_cases hv : i ≤ v <;> simp [hi, hv]

