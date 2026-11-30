-- Prove2me | solution 1 for LeastSquares.localizedBall_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:14.117778+00:00
-- url     : https://prove2.me/submissions/18206697-0441-4e83-8893-c8b26952d950

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {H : Set (X → ℝ)} {δ t : ℝ} (hδt : δ ≤ t) {x : Fin n → X} :
    localizedBall H δ x ⊆ localizedBall H t x := by
  intro _ hh
  exact ⟨hh.1, le_trans hh.2 hδt⟩
end LeastSquares
