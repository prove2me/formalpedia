-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.plus_raiseMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:16:13.006946+00:00
-- url     : https://prove2.me/submissions/bcccbdc5-1e2d-41a1-86e9-1082103c0f1d

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_f2.hex_88.Thm_GroundTheory_Automorphic_GL2Classical_kgc_raiseMat
import Theorems.hex_df.hex_bb.Thm_GroundTheory_Automorphic_GL2Classical_raiseMat_kgc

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
theorem _root_.solution (w : ℂ) (hw : w ≠ 0) :
    kgc w hw * raiseMat = ((starRingEnd ℂ w / w) • raiseMat) * kgc w hw := by
  rw [Matrix.smul_mul, raiseMat_kgc, smul_smul, div_mul_cancel₀ _ hw, kgc_raiseMat]
end GroundTheory.Automorphic.GL2Classical
