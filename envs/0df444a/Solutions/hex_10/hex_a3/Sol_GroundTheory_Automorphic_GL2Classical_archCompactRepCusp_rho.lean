-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.archCompactRepCusp_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:21:13.118547+00:00
-- url     : https://prove2.me/submissions/e0cdaf7a-e86d-492c-991c-865d7cfff261

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_c4.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_archRealEquiv_coe
import Theorems.hex_aa.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_archToReal_inv
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (x : archCompact ℚ 2) (A : Matrix (Fin 2) (Fin 2) ℝ) (ψ : cuspForms ℚ 2) :
    archCompactRepCusp ℚ 2 x ((gkModuleCusp ℚ 2).ρ (lieOfRealMat A) ψ) =
      (gkModuleCusp ℚ 2).ρ (lieOfRealMat ((kMat x : Matrix (Fin 2) (Fin 2) ℝ) * A *
        ((kMat x)⁻¹ : GL (Fin 2) ℝ))) (archCompactRepCusp ℚ 2 x ψ) := by
  have key := (gkModuleCusp ℚ 2).map_ρ x ⟨archRealEquiv.symm A, Submodule.mem_top⟩ ψ
  have e1 : (isExpLieAlgebra ℚ 2).toLie ⟨archRealEquiv.symm A, Submodule.mem_top⟩ = lieOfRealMat A := rfl
  have e2 : (isExpLieAlgebra ℚ 2).toLie ((isExpLieAlgebra ℚ 2).Ad (x : archGroup ℚ 2)
      ⟨archRealEquiv.symm A, Submodule.mem_top⟩) =
      lieOfRealMat ((kMat x : Matrix (Fin 2) (Fin 2) ℝ) * A * ((kMat x)⁻¹ : GL (Fin 2) ℝ)) := by
    apply Subtype.ext
    change (((x : archGroup ℚ 2) : (ArchMatrix ℚ 2)ˣ) : ArchMatrix ℚ 2) * archRealEquiv.symm A *
      ((((x : archGroup ℚ 2)⁻¹ : archGroup ℚ 2) : (ArchMatrix ℚ 2)ˣ) : ArchMatrix ℚ 2) =
        archRealEquiv.symm _
    apply archRealEquiv.injective
    rw [RingEquiv.apply_symm_apply, map_mul, map_mul, RingEquiv.apply_symm_apply, archRealEquiv_coe,
      archRealEquiv_coe, archToReal_inv]
  rw [e1, e2] at key
  exact key
end GroundTheory.Automorphic.GL2Classical
