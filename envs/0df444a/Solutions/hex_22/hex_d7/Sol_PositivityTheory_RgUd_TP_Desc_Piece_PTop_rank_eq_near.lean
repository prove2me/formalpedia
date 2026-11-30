-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.PTop.rank_eq_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:33.057307+00:00
-- url     : https://prove2.me/submissions/d7a5631f-15d3-4e90-8464-500aa0deb3d8

import Definitions.hex_46.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_PieceTop
import Definitions.hex_31.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_IsClosedRank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Topology
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.PTop
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace PositivityTheory.RgUd.TP.Desc.Piece.PTop
theorem _root_.solution {e0 : Matrix (Fin N) (Fin N) k} (h0 : IsIdempotentElem e0) :
    ∃ U ∈ 𝓝 e0, ∀ e ∈ U, IsIdempotentElem e → e.rank = e0.rank := by
  refine ⟨{e | (e * e0 + (1 - e) * (1 - e0)).det ≠ 0}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_ne_fun (Continuous.matrix_det ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const))) continuous_const
    · show (e0 * e0 + (1 - e0) * (1 - e0)).det ≠ 0
      have h1 : (1 - e0) * (1 - e0) = 1 - e0 := h0.one_sub.eq
      rw [h0.eq, h1, add_sub_cancel, det_one]
      exact one_ne_zero
  · intro e he hide
    have hu : IsUnit (e * e0 + (1 - e) * (1 - e0)).det := isUnit_iff_ne_zero.2 he
    have key : e * (e * e0 + (1 - e) * (1 - e0)) = (e * e0 + (1 - e) * (1 - e0)) * e0 := by
      have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hide.eq, sub_self]
      have h2 : (1 - e0) * e0 = 0 := by rw [sub_mul, one_mul, h0.eq, sub_self]
      rw [mul_add, ← mul_assoc, ← mul_assoc, hide.eq, h1, zero_mul, add_zero, add_mul,
        mul_assoc (1 - e), h2, mul_zero, add_zero, mul_assoc, h0.eq]
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det _ e hu, key, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu]
end PositivityTheory.RgUd.TP.Desc.Piece.PTop
