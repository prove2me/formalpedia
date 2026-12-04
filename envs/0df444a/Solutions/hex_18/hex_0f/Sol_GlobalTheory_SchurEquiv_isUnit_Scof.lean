-- Prove2me | solution 1 for GlobalTheory.SchurEquiv.isUnit_Scof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:55.059719+00:00
-- url     : https://prove2.me/submissions/ee8e5c1e-bff9-432a-a0f5-d4376ee4f21e

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionWhittakerEquivariant
import Theorems.hex_c7.hex_8e.Thm_GlobalTheory_SchurEquiv_blk_eq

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
open GlobalTheory GlobalTheory.SchurEquiv
open Matrix
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace GlobalTheory.SchurEquiv
theorem _root_.solution {m r : ℕ} (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) (hM : IsUnit M.det)
    (hD : IsUnit (Dof M).det) : IsUnit (Scof M).det := by
  letI := (Dof M).invertibleOfIsUnitDet hD
  have h1 : M.det = (Dof M).det * (Scof M).det := by
    have e : (blk M).det = M.det := Matrix.det_submatrix_equiv_self _ _
    rw [← e, blk_eq, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]; rfl
  rw [h1] at hM
  exact isUnit_of_mul_isUnit_right hM
end GlobalTheory.SchurEquiv
