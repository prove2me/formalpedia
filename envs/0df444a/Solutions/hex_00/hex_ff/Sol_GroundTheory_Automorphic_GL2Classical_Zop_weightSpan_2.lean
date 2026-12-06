-- Prove2me | solution 2 for GroundTheory.Automorphic.GL2Classical.Zop_weightSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:17.784327+00:00
-- url     : https://prove2.me/submissions/6faf4ac5-2d2b-40a9-84f7-a6f1fa8617cb

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_2a.hex_c6.Thm_GroundTheory_Automorphic_GL2Classical_Zop_commute
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_Automorphic_GL2Classical_Zop_T
import Theorems.hex_16.hex_98.Thm_GroundTheory_Automorphic_GL2Classical_Zop_reflSpan
import Theorems.hex_2c.hex_c1.Thm_GroundTheory_Automorphic_GL2Classical_weightSpan_map_mem
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution : ∀ v ∈ weightSpan f, Zop v ∈ weightSpan f := by
  refine weightSpan_map_mem f Zop fun i v hv => ?_
  rcases i with j | j
  · obtain ⟨t, ht, rfl⟩ := hv
    have hc := ((Zop_commute raiseMat).pow_right j).eq
    rw [← Module.End.mul_apply, hc, Module.End.mul_apply, Zop_T f ht, map_zero]
    exact zero_mem _
  · obtain ⟨s, hs, rfl⟩ := hv
    have hc := ((Zop_commute lowerMat).pow_right j).eq
    rw [← Module.End.mul_apply, hc, Module.End.mul_apply, Zop_reflSpan f hs, map_zero]
    exact zero_mem _
end GroundTheory.Automorphic.GL2Classical
