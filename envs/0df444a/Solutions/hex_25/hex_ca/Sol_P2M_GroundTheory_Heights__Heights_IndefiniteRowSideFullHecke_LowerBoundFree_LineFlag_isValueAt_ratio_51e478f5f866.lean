-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_ratio_51e478f5f866
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:25.899854+00:00
-- url     : https://prove2.me/submissions/ea5e5a4e-7fef-484a-8b0f-ea1bc0ee3fca

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_ef.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
import Theorems.hex_13.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isMultiHomog_X_line_5b92169b8b7f
import Theorems.hex_1b.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_yLine_ne_zero_0b6fa5d5751c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
theorem _root_.solution (z : (Σ _ : Unit, Fin 2) → ℂ) (i c : Fin 2) (hc : z ⟨(), c⟩ ≠ 0) :
    IsValueAt yLine (yLine ⟨(), i⟩ / yLine ⟨(), c⟩) z (z ⟨(), i⟩ / z ⟨(), c⟩) := by
  refine ⟨fun _ => 1, X ⟨(), i⟩, X ⟨(), c⟩, isMultiHomog_X_line i, isMultiHomog_X_line c, ?_, ?_, ?_, ?_⟩
  · simpa using yLine_ne_zero _
  · have := yLine_ne_zero ⟨(), c⟩
    simp only [aeval_X]
    field_simp
  · simpa using hc
  · simp
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
