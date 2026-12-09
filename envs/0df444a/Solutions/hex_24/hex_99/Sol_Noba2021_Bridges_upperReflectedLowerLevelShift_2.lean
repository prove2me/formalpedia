-- Prove2me | solution 2 for Noba2021.Bridges.upperReflectedLowerLevelShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:54:58.660448+00:00
-- url     : https://prove2.me/submissions/f5cb734c-feba-43f2-a88b-c87913fd56dd

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x l : ℝ) :
    firstBelow (upper M a x) l = firstBelow (upper M (a-l) (x-l)) 0 := by
  have h (t : ℝ≥0) (ω : Ω) : upper M (a-l) (x-l) t ω = upper M a x t ω-l := by
    unfold upper
    rw [show (a-l)-(x-l)=a-x by ring]
    ring
  funext ω
  unfold firstBelow
  congr 1
  ext t
  constructor
  · rintro ⟨s,hs,hh,rfl⟩
    exact ⟨s,hs,by rw [h]; linarith,rfl⟩
  · rintro ⟨s,hs,hh,rfl⟩
    rw [h] at hh
    exact ⟨s,hs,by linarith,rfl⟩
