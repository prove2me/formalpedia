-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveJumpCoreCoordinateLawWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T22:06:25.154872+00:00
-- url     : https://prove2.me/submissions/6ca2a4e7-fb69-466f-ac95-73d3d7000496

import Theorems.hex_2b.hex_a9.Thm_Noba2021_Bridges_levyTripletExistenceWithChapterEight
import Theorems.hex_88.hex_0f.Thm_Noba2021_Bridges_finitePositiveJumpCoreCoordinateLawFromExistence
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (M : Model P F) (R : Measure Ξ) [IsProbabilityMeasure R]
    (hfin : M.ν (Ioi 0) < ⊤)
    (J : ℝ≥0 → Ξ → ℝ) (hJ : IsLevyProcess J R) (hJm : ∀ t, Measurable (J t))
    (hJc : ∀ t ξ, charFun (R.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂M.ν))) :
    ∃ (Λ : Type) (mΛ : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := mΛ
      ∃ (Q : Measure Λ) (Y : ℝ≥0 → Λ → ℝ) (S : LevyKhintchineTriple), IsProbabilityMeasure Q ∧
        IsLevyProcess Y Q ∧ (∀ t, Measurable (Y t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) := by
  exact Noba2021.Bridges.finitePositiveJumpCoreCoordinateLawFromExistence M R hfin J hJ hJm hJc
    Noba2021.Bridges.levyTripletExistenceWithChapterEight
