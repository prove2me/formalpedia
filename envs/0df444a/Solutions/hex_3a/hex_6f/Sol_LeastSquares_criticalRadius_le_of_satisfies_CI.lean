-- Prove2me | solution 1 for LeastSquares.criticalRadius_le_of_satisfies_CI
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:20:19.744153+00:00
-- url     : https://prove2.me/submissions/5dfcbdc6-d314-4423-b19f-cfb6c66886b0

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Theorems.hex_76.hex_2a.Thm_LeastSquares_CriticalInequalitySet_bddBelow

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_CI : satisfiesCriticalInequality n σ δ H x) :
    criticalRadius n σ H x ≤ δ := by
  apply csInf_le CriticalInequalitySet_bddBelow
  exact ⟨hδ_pos, hδ_CI⟩
end LeastSquares
