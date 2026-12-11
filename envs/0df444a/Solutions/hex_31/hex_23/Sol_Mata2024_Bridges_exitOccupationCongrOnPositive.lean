-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationCongrOnPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:56.084542+00:00
-- url     : https://prove2.me/submissions/c0260a0e-9008-4061-a8a1-349eed18822f

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_48.hex_26.Thm_Mata2024_Bridges_rawShiftedLowerClockContinuity
import Theorems.hex_32.hex_08.Thm_Mata2024_Bridges_rawStrictBelowIgnoresTimeZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x : ℝ) (hx : 0<x) (f g : ℝ→ℝ) (h : EqOn f g (Ioi 0)) :
    exitOccupation M q b x f = exitOccupation M q b x g := by
  let R (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  have HC := (Mata2024.Bridges.rawShiftedLowerClockContinuity M hM x hx).mono (fun _ h => h.2)
  unfold exitOccupation occupation
  apply integral_congr_ae
  filter_upwards [HC] with ω ho
  have hRaw : weakBelow R 0 ω = firstBelow R 0 ω := ho.trans
    (Mata2024.Bridges.rawStrictBelowIgnoresTimeZero M.X ω x 0 (by
      simp only [congrFun M.levy.start_zero ω,add_zero]; exact hx.le))
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only
  split_ifs with hT
  · have H : 0<x+M.X t.toNNReal ω := by
      by_contra! hneg
      have hh := hT.trans_le (min_le_right _ _)
      change (t.toNNReal:WithTop ℝ≥0) < firstBelow R 0 ω at hh
      rw [← hRaw] at hh
      exact hh.not_ge (sInf_le ⟨t.toNNReal,hneg,rfl⟩)
    rw [h H]
  · rfl
