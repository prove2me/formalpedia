-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.isGKFStable_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:13:58.162412+00:00
-- url     : https://prove2.me/submissions/cf1640d7-f211-48d8-a7e0-1bd87ffe6b61

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_9b.hex_5f.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_weightSpan
import Theorems.hex_b8.hex_3c.Thm_GroundTheory_Automorphic_GL2Classical_finRepCusp_weightSpan
import Theorems.hex_33.hex_88.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062
import Theorems.hex_23.hex_4c.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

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
theorem solution : IsGKFStable (weightSpan f) := by
  exact ⟨fun X v hv => by rw [gkModuleCusp_ρ_eq_cuspOp]; exact cuspOp_weightSpan f _ v hv,
    fun x v hv => σc_weightSpan f x v hv, fun g v hv => finRepCusp_weightSpan f g v hv⟩
