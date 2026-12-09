-- Prove2me | solution 1 for Noba2021.Bridges.actualTripletTargetedAdapter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:11.610297+00:00
-- url     : https://prove2.me/submissions/3c2406ea-6c08-43b8-ac8c-0c97a89cf1e6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_d1.hex_ad.Def_Kyprianou_Ch01_LevyTripletExponentTargeted
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ hν : IsLevyMeasure M.ν,
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (M.X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent ⟨M.γ,M.σ2,M.ν,hν⟩ ξ) := by
  refine ⟨⟨M.triplet.1,M.triplet.2.1⟩, ?_⟩
  intro t ξ
  have hm : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hf : Continuous (fun z : ℝ => Complex.exp ((ξ : ℂ) * (z : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  have hel (z : ℝ) :
      (ξ : ℂ) * (z : ℂ) * Complex.I = Complex.I * ((ξ*z : ℝ) : ℂ) := by
    push_cast
    ring
  simp_rw [hel]
  rw [M.triplet.2.2.2 t ξ]
  unfold Kyprianou.Ch01.levyTripleExponent
  congr 2
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have he (z : ℝ) : (z : ℂ) * (ξ : ℂ) * Complex.I =
      Complex.I * ((ξ*z : ℝ) : ℂ) := by
    push_cast
    ring
  by_cases hz : |z| < 1 <;> simp only [levyCompensatedIntegrand,he,hz,
    if_true,if_false,mul_one,mul_zero]
