-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_inv_35d403b074ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:31.553271+00:00
-- url     : https://prove2.me/submissions/96e86478-25f5-47d6-b7c8-2d6c4357df24

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_ef.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_MuLine
import Theorems.hex_81.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_eval_eq_zero_of_mem_mcPts_db46e4f02c8a
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2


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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ωf : Type} [Field Ωf]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
theorem _root_.solution {y : (Σ k, ι k) → Ωf} {s : Ωf} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) {v : ℂ} (h : IsValueAt y s z v) (hv : v ≠ 0) :
    IsValueAt y s⁻¹ z v⁻¹ := by
  obtain ⟨d, g, h0, hg, hh, hy, heq, hz0, rfl⟩ := h
  have hgz : eval z (map (Int.castRingHom ℂ) g) ≠ 0 := fun h' => hv (by rw [h', zero_div])
  have hgy : aeval y g ≠ 0 := fun h' =>
    hgz (eval_eq_zero_of_mem_mcPts hz (mem_mCoordIdeal_of_aeval_eq_zero y hg h'))
  have hs : s ≠ 0 := fun h' => hgy (by rw [heq, h', zero_mul])
  refine ⟨d, h0, g, hh, hg, hgy, ?_, hgz, ?_⟩
  · rw [heq]; field_simp
  · rw [inv_div]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
