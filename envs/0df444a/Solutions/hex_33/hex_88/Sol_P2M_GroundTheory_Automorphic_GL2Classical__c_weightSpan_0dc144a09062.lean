-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical__c_weightSpan_0dc144a09062
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:13.264831+00:00
-- url     : https://prove2.me/submissions/4df75744-1cd5-4672-abcb-a9df5e582ad5

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_ab.hex_8e.Thm_GroundTheory_Automorphic_GL2Classical_IsRefl_mul_isRefl
import Theorems.hex_8a.hex_0f.Thm_GroundTheory_Automorphic_GL2Classical_IsRefl_mul_isRot
import Theorems.hex_5b.hex_1e.Thm_GroundTheory_Automorphic_GL2Classical_Lop_pow_mem
import Theorems.hex_57.hex_06.Thm_GroundTheory_Automorphic_GL2Classical_Rop_pow_mem
import Theorems.hex_cd.hex_b5.Thm_GroundTheory_Automorphic_GL2Classical_archCompactRepCusp_translateSpanCusp
import Theorems.hex_62.hex_eb.Thm_GroundTheory_Automorphic_GL2Classical_isRot_or_isRefl
import Theorems.hex_12.hex_ef.Thm_GroundTheory_Automorphic_GL2Classical_reflSpan_induction
import Theorems.hex_2c.hex_c1.Thm_GroundTheory_Automorphic_GL2Classical_weightSpan_map_mem
import Theorems.hex_6b.hex_17.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Lop_refl_c04aa6905b92
import Theorems.hex_9e.hex_9c.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Lop_rot_49033c48328b
import Theorems.hex_6d.hex_84.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Rop_refl_5500997e9596
import Theorems.hex_87.hex_c4.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Rop_rot_8936c68a72b1
import Theorems.hex_3b.hex_8e.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_mul_apply_8455bd8ed7d0
import Theorems.hex_36.hex_0c.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_pow_c81e424809ca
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
theorem solution (x : archCompact ℚ 2) : ∀ v ∈ weightSpan f, σc x v ∈ weightSpan f := by
  refine weightSpan_map_mem f (σc x) fun i v hv => ?_
  rcases i with j | j
  · obtain ⟨t, ht, rfl⟩ := hv
    rcases isRot_or_isRefl x with ⟨w, hw, h1, hK⟩ | ⟨w, hw, h1, hK⟩
    · rw [σc_pow (σc_Rop_rot hK) j t, archCompactRepCusp_translateSpanCusp f x hw h1 hK ht, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Rop_pow_mem f j ht))
    · rw [σc_pow (σc_Rop_refl hK) j t]
      exact Submodule.smul_mem _ _ (Lop_pow_mem f j (Submodule.subset_span ⟨x, ⟨w, hw, h1, hK⟩, t, ht, rfl⟩))
  · obtain ⟨s, hs, rfl⟩ := hv
    refine reflSpan_induction f (P := fun s => σc x ((Lop ^ j) s) ∈ weightSpan f)
      (by rw [map_zero, map_zero]; exact zero_mem _)
      (fun a b ha hb => by rw [map_add, map_add]; exact add_mem ha hb)
      (fun c a ha => by rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ ha) (fun y hy t ht => ?_) hs
    rcases isRot_or_isRefl x with ⟨w, hw, h1, hK⟩ | ⟨w, hw, h1, hK⟩
    · rw [σc_pow (σc_Lop_rot hK) j, σc_mul_apply]
      have hxy : IsRefl (x * y) := IsRefl.mul_isRot ⟨w, hw, h1, hK⟩ hy
      exact Submodule.smul_mem _ _ (Lop_pow_mem f j (Submodule.subset_span ⟨x * y, hxy, t, ht, rfl⟩))
    · rw [σc_pow (σc_Lop_refl hK) j, σc_mul_apply]
      obtain ⟨w', hw', h1', hK'⟩ := IsRefl.mul_isRefl ⟨w, hw, h1, hK⟩ hy
      rw [archCompactRepCusp_translateSpanCusp f (x * y) hw' h1' hK' ht, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Rop_pow_mem f j ht))
