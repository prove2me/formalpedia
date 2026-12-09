-- Prove2me | solution 1 for Noba2021.Bridges.selectedBarrierSpecification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:12:41.53758+00:00
-- url     : https://prove2.me/submissions/da8f77a3-1088-4e31-be04-1929eb2f3d9f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ)
    (h : ∃ π : Policy Ω, IsBarrier M a x π) :
    IsBarrier M a x (barrier M a x) := by
  classical
  rw [barrier, dif_pos h]
  exact Classical.choose_spec h
