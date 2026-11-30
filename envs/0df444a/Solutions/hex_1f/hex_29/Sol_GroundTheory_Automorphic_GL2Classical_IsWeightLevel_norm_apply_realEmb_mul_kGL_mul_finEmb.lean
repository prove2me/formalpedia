-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.IsWeightLevel.norm_apply_realEmb_mul_kGL_mul_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:56:23.525701+00:00
-- url     : https://prove2.me/submissions/dc5dd45d-dcee-4baf-bafa-54910e0855e4

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
import Theorems.hex_35.hex_b9.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_mul_finEmb_comm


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
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
namespace IsWeightLevel
theorem _root_.solution {φ : AdelicGL ℚ 2 → ℂ}
    (hφ : IsWeightLevel N k φ) (X : GL (Fin 2) ℝ) {w : ℂ} (hw : w ≠ 0) (c : FiniteAdelicGL ℚ 2) :
    ‖φ (realEmb (X * kGL w hw) * finEmb ℚ 2 c)‖ = ‖φ (realEmb X * finEmb ℚ 2 c)‖ := by
  have e : realEmb (X * kGL w hw) * finEmb ℚ 2 c = realEmb X * finEmb ℚ 2 c * realEmb (kGL w hw) := by
    rw [map_mul, mul_assoc, realEmb_mul_finEmb_comm (kGL w hw) c, ← mul_assoc]
  have hn : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hw)]
  rw [e, hφ.right_kGL, norm_mul, norm_zpow, hn, _root_.one_zpow, one_mul]
end IsWeightLevel
end GroundTheory.Automorphic.GL2Classical
