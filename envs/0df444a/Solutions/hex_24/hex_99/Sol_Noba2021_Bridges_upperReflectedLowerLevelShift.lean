-- Prove2me | solution 1 for Noba2021.Bridges.upperReflectedLowerLevelShift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:54:54.502788+00:00
-- url     : https://prove2.me/submissions/53d1cd9e-0930-4486-8dbe-76e30c8519e6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x l : ℝ) :
    firstBelow (upper M a x) l = firstBelow (upper M (a-l) (x-l)) 0 := by
  funext ω
  have h : ∀ s, upper M (a-l) (x-l) s ω = upper M a x s ω - l := by
    intro s
    simp only [upper]
    rw [show a - l - (x - l) = a - x by ring]
    ring
  simp only [firstBelow, h, sub_neg]
