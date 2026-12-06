-- Prove2me | solution 2 for GroundTheory.Automorphic.GL2Classical.isGKFStable_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:44.376437+00:00
-- url     : https://prove2.me/submissions/ce652f46-4ebc-4efd-9eb5-bab6d4bdf6cc

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_9b.hex_5f.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_weightSpan
import Theorems.hex_33.hex_88.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062
import Theorems.hex_b8.hex_3c.Thm_GroundTheory_Automorphic_GL2Classical_finRepCusp_weightSpan
import Theorems.hex_23.hex_4c.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : IsGKFStable (weightSpan f) :=
  ⟨fun X v hv => by rw [gkModuleCusp_ρ_eq_cuspOp]; exact cuspOp_weightSpan f _ v hv,
    fun x v hv => σc_weightSpan f x v hv, fun g v hv => finRepCusp_weightSpan f g v hv⟩
end GroundTheory.Automorphic.GL2Classical
