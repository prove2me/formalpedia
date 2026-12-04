-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical_gkModuleCusp___eq_cuspOp_9106f542eca6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:29:28.940055+00:00
-- url     : https://prove2.me/submissions/eea2cf61-190c-45e9-bfab-a13bacb06b4d

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_d8.hex_71.Thm_GroundTheory_Automorphic_GL2Classical_cuspToArch_cuspOp
import Theorems.hex_6f.hex_01.Thm_GroundTheory_Automorphic_GL2Classical_cuspToArch_injective
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_ae.hex_0c.Thm_GroundTheory_Automorphic_GL2Classical_complexOpGL2_map_ofReal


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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    (gkModuleCusp ℚ 2).ρ X = cuspOp ((lieRealMat X).map (↑)) := by
  ext ψ : 1
  apply cuspToArch_injective
  rw [cuspToArch_cuspOp, complexOpGL2_map_ofReal, realOpGL2, lieOfRealMat_lieRealMat]
  rfl
end GroundTheory.Automorphic.GL2Classical
