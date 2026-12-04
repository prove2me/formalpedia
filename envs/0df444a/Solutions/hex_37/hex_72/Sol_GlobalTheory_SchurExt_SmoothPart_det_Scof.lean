-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.det_Scof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:38.489396+00:00
-- url     : https://prove2.me/submissions/e8f41661-ed97-441a-b95d-f10a66f68a60

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) {m r : ℕ}
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) (hM : IsUnit M.det)
    (hD : IsUnit (Dof M).det) : IsUnit (Scof M).det := by
  letI := (blk M).toBlocks₂₂.invertibleOfIsUnitDet hD
  have h1 : M.det = (Dof M).det * (Scof M).det := by
    rw [← Matrix.det_submatrix_equiv_self (eqv m r).symm M]
    have := Matrix.det_fromBlocks₂₂ (blk M).toBlocks₁₁ (blk M).toBlocks₁₂ (blk M).toBlocks₂₁ (blk M).toBlocks₂₂
    rw [Matrix.fromBlocks_toBlocks] at this
    rw [show M.submatrix (eqv m r).symm (eqv m r).symm = blk M from rfl, this, Matrix.invOf_eq_nonsing_inv]
    rfl
  rw [h1] at hM
  exact isUnit_of_mul_isUnit_right hM
end GlobalTheory.SchurExt.SmoothPart
