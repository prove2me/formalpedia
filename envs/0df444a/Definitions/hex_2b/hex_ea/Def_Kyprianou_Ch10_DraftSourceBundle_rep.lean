-- Prove2me | Definitions.hex_2b.hex_ea.Def_Kyprianou_Ch10_DraftSourceBundle_rep
-- name    : Kyprianou_Ch10_DraftSourceBundle_rep
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-06T00:10:00.832219+00:00
-- url     : https://prove2.me/theorems/2beabab0-779e-5aad-b9c5-7a6f5bb5b28d
-- title:
--   Kyprianou_Ch10_DraftSourceBundle_rep (guarded infinity case)
-- statement:
--   Repaired Chapter 10 definition layer. The stopping times extinction and upcross take the value top when the hitting set is empty, so the never-crossed case is separated from the crossed case.
-- source:
--   Kyprianou (2006), Chapter 10; guard repair of the platform definition Kyprianou_Ch10_DraftSourceBundle

import Definitions.hex_0d.hex_d6.Def_Kyprianou_Ch10_Core06_rep
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
namespace Kyprianou.Ch10.StageE1
theorem firstNegative_positive_probability_of_levyLaw
    {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hLaw : Levy.HasLevyLaw X)
    (x : Time) (hx : 0 < x) :
    0 < X.law (x : ℝ)
      {ω : Ω | 0 < Levy.firstStrictNegative X.path ω} := by
  letI : IsProbabilityMeasure (X.law (x : ℝ)) := X.probability (x : ℝ)
  have hSubset :
      {ω : Ω | X.path 0 ω = (x : ℝ)} ⊆
      {ω : Ω | 0 < Levy.firstStrictNegative X.path ω} := by
    intro ω hω
    exact firstNegative_strictPositive_of_rightContinuous X
      hLaw ω x hx hω
  calc
    (0 : Mass) < 1 := by norm_num
    _ = X.law (x : ℝ)
      {ω : Ω | X.path 0 ω = (x : ℝ)} :=
        (X.initial (x : ℝ)).symm
    _ ≤ X.law (x : ℝ)
      {ω : Ω | 0 < Levy.firstStrictNegative X.path ω} :=
        measure_mono hSubset

theorem liftedLevy_clock_conditioning_denominator_positive
    {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hLaw : Levy.HasLevyLaw X)
    (x q : Time) (hx : 0 < x) (hq : 0 < q) :
    0 < (liftPositiveJumpPaths X).law (x : ℝ)
      {p : Ω × ℝ |
        Levy.firstStrictNegative (liftPositiveJumpPaths X).path p >
          expClock q p} := by
  letI : IsProbabilityMeasure (X.law (x : ℝ)) := X.probability (x : ℝ)
  have hPositive :=
    firstNegative_positive_probability_of_levyLaw X hLaw x hx
  have hRectangle :=
    coupled_clock_survival_positive_of_lifetime
      (X.law (x : ℝ)) (Levy.firstStrictNegative X.path) q hq hPositive
  exact hRectangle

end Kyprianou.Ch10.StageE1


