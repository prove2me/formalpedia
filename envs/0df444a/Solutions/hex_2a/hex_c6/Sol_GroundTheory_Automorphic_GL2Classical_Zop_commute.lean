-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Zop_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:36.056321+00:00
-- url     : https://prove2.me/submissions/721df896-f9fc-481d-9a68-f579db2886ce

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_2e.hex_c2.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_zero
import Theorems.hex_fd.hex_30.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_lie
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (B : Matrix (Fin 2) (Fin 2) ℂ) : Commute Zop (cuspOp B) := by
  have := cuspOp_lie 1 B
  rw [Matrix.one_mul, Matrix.mul_one, sub_self, cuspOp_zero] at this
  exact sub_eq_zero.1 this.symm
end GroundTheory.Automorphic.GL2Classical
