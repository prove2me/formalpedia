-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsGKFStable.cuspOp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:15:29.285485+00:00
-- url     : https://prove2.me/submissions/b319b921-f38c-423d-85ce-4a38c2942646

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan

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
namespace IsGKFStable
theorem _root_.solution {W : Submodule ℂ (cuspForms ℚ 2)} (hW : IsGKFStable W) (B : Matrix (Fin 2) (Fin 2) ℂ)
    {v : cuspForms ℚ 2} (hv : v ∈ W) : cuspOp B v ∈ W :=
  add_mem (hW.1 _ v hv) (Submodule.smul_mem _ _ (hW.1 _ v hv))
end IsGKFStable
end GroundTheory.Automorphic.GL2Classical
