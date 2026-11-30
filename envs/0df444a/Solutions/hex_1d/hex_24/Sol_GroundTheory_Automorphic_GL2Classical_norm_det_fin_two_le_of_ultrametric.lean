-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.norm_det_fin_two_le_of_ultrametric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:50:45.482138+00:00
-- url     : https://prove2.me/submissions/41020cf1-c5ab-41d0-bcc8-f2a539ac8302

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {E : Type*} [NormedField E] [IsUltrametricDist E]
    (M : Matrix (Fin 2) (Fin 2) E) {m : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ m) : ‖M.det‖ ≤ m ^ 2 := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (hM 0 0)
  rw [det_fin_two, sq, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hM 0 0) (hM 1 1) (norm_nonneg _) hm
  · rw [norm_neg, norm_mul]
    exact mul_le_mul (hM 0 1) (hM 1 0) (norm_nonneg _) hm
end GroundTheory.Automorphic.GL2Classical
