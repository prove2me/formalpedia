-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.mckeanFiniteThresholdContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:10.291209+00:00
-- url     : https://prove2.me/submissions/2792054f-d390-4c73-b7fd-e52b9b6a27fe

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_fd.hex_c1.Thm_Kyprianou_Ch09_McKean_strictPassageRunningInfimumGeometry

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    ∀ x : ℝ,
      let m := killedInfimumMoment P ν X e
      let z := Real.log (K*m)
      let τ := firstStrictBelow (fun t ω => x + X t ω) z
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = (t : WithTop ℝ≥0) → x + X t ω ≤ z := by
  intro x m z τ
  filter_upwards [hX.1.cadlag_ae] with ω hω
  let f := fun t : ℝ≥0 => x + X t ω
  have hRight (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t :=
    continuousWithinAt_const.add (hω t).1
  have hLeft (t : ℝ≥0) : ∃ l, Tendsto f (𝓝[Iio t] t) (𝓝 l) :=
    let ⟨l, hl⟩ := (hω t).2
    ⟨x+l, tendsto_const_nhds.add hl⟩
  have hB : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤
      ((1 : ℝ≥0) : WithTop ℝ≥0)}) := by
    simpa only [Set.Icc, zero_le, true_and, WithTop.coe_le_coe] using
      (Kyprianou.Ch09.McKean.compactAndDriftPathBounds f hRight hLeft).1 1 |>.1
  have hPos : (0 : WithTop ℝ≥0) < ((1 : ℝ≥0) : WithTop ℝ≥0) :=
    WithTop.coe_lt_coe.mpr zero_lt_one
  exact (Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry f z
    ((1 : ℝ≥0) : WithTop ℝ≥0) hPos hRight hB).2.2.1
