-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.det_archToReal_expG_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:46.160324+00:00
-- url     : https://prove2.me/submissions/6e46b0d4-d974-494a-8158-30a7dfb7d7f6

import Mathlib
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Theorems.hex_cc.hex_15.Thm_GroundTheory_Automorphic_GL2Classical_archToReal_mul
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl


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
open scoped MatrixGroups ModularForm Manifold ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (X : archLie ℚ 2) :
    0 < (archToReal ((isExpLieAlgebra ℚ 2).expG X)).det.val := by
  have hX : X = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • X := by rw [← add_smul]; norm_num
  have hsq : (isExpLieAlgebra ℚ 2).expG X =
      (isExpLieAlgebra ℚ 2).expG ((1 / 2 : ℝ) • X) * (isExpLieAlgebra ℚ 2).expG ((1 / 2 : ℝ) • X) := by
    apply Subtype.ext
    apply Units.ext
    change NormedSpace.exp ((X : archLie ℚ 2) : ArchMatrix ℚ 2) = NormedSpace.exp _ * NormedSpace.exp _
    conv_lhs => rw [hX]
    exact exp_add_of_commute' ℝ (Commute.refl _)
  rw [hsq, archToReal_mul, map_mul, Units.val_mul]
  exact mul_self_pos.2 (Units.ne_zero _)
end GroundTheory.Automorphic.GL2Classical
