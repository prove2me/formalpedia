-- Prove2me | solution 1 for Mata2024.Bridges.stoppedCoordinateSupFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:17:07.965453+00:00
-- url     : https://prove2.me/submissions/a6da7889-4cda-4346-ad54-b6ce5bf9f8e4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_23.hex_df.Thm_Mata2024_Bridges_finiteExtremaFromUnitMoment
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F) (hM : Integrable (M.X 1) P)
    (T : ℝ≥0) :
    let S (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
    Integrable S P ∧ ∀ᵐ ω ∂P, ∀ t≤T, |M.X t ω|≤S ω := by
  dsimp only
  refine ⟨Mata2024.Bridges.finiteExtremaFromUnitMoment P F M hM T,?_⟩
  filter_upwards [M.levy.cadlag_ae] with ω ho
  obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) ho T
  have hb : BddAbove ((fun s : ℝ≥0 => |M.X s ω|) '' Icc 0 T) :=
    ⟨C,by
      rintro x ⟨s,hs,he⟩
      change x ≤ C
      rw [← he]
      exact h s hs.2⟩
  intro t ht
  change |M.X t ω| ≤ sSup ((fun s : ℝ≥0 => |M.X s ω|) '' Icc 0 T)
  exact le_csSup hb ⟨t,⟨by positivity,ht⟩,rfl⟩
