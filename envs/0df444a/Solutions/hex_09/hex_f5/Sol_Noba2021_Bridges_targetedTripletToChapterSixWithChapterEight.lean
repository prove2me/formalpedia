-- Prove2me | solution 1 for Noba2021.Bridges.targetedTripletToChapterSixWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:38:53.646863+00:00
-- url     : https://prove2.me/submissions/c1ac29c9-22b8-49d6-95b6-92e9247840ec

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hM : ∀ t, Measurable (X t)) (S : LevyKhintchineTriple)
    (hChar : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) :
    Kyprianou.Ch06.IsLevyKhintchineTriplet P X S.drift S.gaussianVariance S.levyMeasure := by
  let ν := S.levyMeasure
  have H (ξ : ℝ) (z : ℝ) : levyCompensatedIntegrand ξ z =
      Complex.exp (Complex.I *((ξ*z:ℝ):ℂ))-1-
      (if |z|<1 then Complex.I*((ξ*z:ℝ):ℂ) else 0) := by
    have h : (z:ℂ)*(ξ:ℂ)*Complex.I = Complex.I*((ξ*z:ℝ):ℂ) := by push_cast; ring
    simp [levyCompensatedIntegrand,h]
  refine ⟨S.levyMeasure_isLevyMeasure.1,S.levyMeasure_isLevyMeasure.2,?_,?_⟩
  · intro ξ
    rw [← funext (H ξ)]
    exact ProbabilityTheory.integrable_levyCompensatedIntegrand S.levyMeasure_isLevyMeasure ξ
  · intro t ξ
    have ht := hChar t ξ
    have hf : Continuous (fun z : ℝ => Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I)) := by fun_prop
    rw [charFun_apply_real,integral_map (hM t).aemeasurable hf.measurable.aestronglyMeasurable] at ht
    have hEq (z : ℝ) : (ξ:ℂ)*(z:ℂ)*Complex.I=Complex.I*((ξ*z:ℝ):ℂ) := by push_cast; ring
    simpa only [hEq,Kyprianou.Ch01.levyTripleExponent,H] using ht
