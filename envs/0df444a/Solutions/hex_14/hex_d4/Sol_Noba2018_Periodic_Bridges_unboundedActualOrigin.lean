-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.unboundedActualOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:15:18.047968+00:00
-- url     : https://prove2.me/submissions/7fafc02d-33b4-4f24-b0ad-79955bc408d0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_1f.hex_6c.Thm_AvramDividend_Classical_scaleFunction_zero_origin_infinite_small_jumps
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (h : ¬ L.BoundedVariation) : W 0 = 0 := by
  by_cases hσ : L.σ = 0
  · have hinf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂L.ν) = ⊤ :=
      top_unique (le_of_not_gt fun ht => h ⟨hσ,ht⟩)
    exact scaleFunction_zero_origin_infinite_small_jumps L hσ hinf q hq W hW
  · exact scaleFunction_zero_origin_gaussian_without_standing L q hq W hW
      (lt_of_le_of_ne L.σ_nonneg (Ne.symm (show L.σ ≠ 0 from hσ)))
