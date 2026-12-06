-- Prove2me | solution 2 for GlobalTheory.T.relative_jacquet_rep_equiv_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:33.587346+00:00
-- url     : https://prove2.me/submissions/cb9536f3-4e2c-4691-b49f-5ac3054865e5

import Mathlib
import Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRow
import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_4f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRowStatement
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_b0.hex_bc.Thm_GlobalTheory_SmGL_RowOneCell_rowJac_swap_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell Matrix
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ), Nonempty (Representation.Equiv ((relJac (rowPart u v) ((extTensor (detRep (Fin u) χ₁)
      (detRep (Fin (v + 1)) χ₂)).comp (leviTwo k (Fin u) (Fin (v + 1))).symm.toMonoidHom)).comp
        (swapBlocks k fun i j => Fin (sz u v i j))) (piTensor (colRep χ₁ χ₂ u v))) := by
  first | exact @GlobalTheory.SmGL.RowOneCell.rowJac_swap_equiv | exact GlobalTheory.SmGL.RowOneCell.rowJac_swap_equiv | (intros; apply GlobalTheory.SmGL.RowOneCell.rowJac_swap_equiv <;> assumption)
end _root_.GlobalTheory.T
