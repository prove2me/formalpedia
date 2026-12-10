-- Prove2me | solution 1 for Mata2024.Bridges.ubvRunningSupPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:44:34.131433+00:00
-- url     : https://prove2.me/submissions/7498600a-f611-4e47-b8cc-d00bd9d305d1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hV : ¬BV M) :
    ∀ᵐ ω ∂P, ∀ t>0, 0<LevyExtrema.SBA.runSup (fun s => M.X s ω) t := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  filter_upwards [Noba2021.Bridges.ubvStrictPassageZero N hV,M.levy.cadlag_ae] with ω ho hc
  intro t ht
  have H : Noba2021.firstAbove M.X 0 ω < (t:WithTop ℝ≥0) := by
    rw [ho.1]
    exact WithTop.coe_lt_coe.mpr ht
  change sInf {y : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0<s ∧ 0<M.X s ω ∧ y=(s:WithTop ℝ≥0)} < _ at H
  obtain ⟨_,⟨s,hs,hX,rfl⟩,hs'⟩ := sInf_lt_iff.mp H
  obtain ⟨C,hC,hB⟩ := Noba2021.Bridges.cadlagCompactBound (fun u => M.X u ω) hc t
  have hb : BddAbove ((fun u => M.X u ω) '' Icc 0 t) := ⟨C,by
    rintro _ ⟨u,hu,rfl⟩
    exact (le_abs_self _).trans (hB u hu.2)⟩
  exact hX.trans_le (le_csSup hb ⟨s,⟨bot_le,(WithTop.coe_lt_coe.mp hs').le⟩,rfl⟩)
