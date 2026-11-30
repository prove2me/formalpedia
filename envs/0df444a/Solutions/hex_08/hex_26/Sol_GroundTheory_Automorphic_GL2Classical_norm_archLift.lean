-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.norm_archLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:31:40.624871+00:00
-- url     : https://prove2.me/submissions/ee8f62f4-f4e4-4eb9-a54e-58438fadae41

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
import Theorems.hex_72.hex_60.Thm_GroundTheory_Automorphic_GL2Classical_im_smul_I


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : ℍ → ℂ) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) :
    ‖archLift k f h‖ = Real.sqrt (h • I).im ^ k * ‖f (h • I)‖ := by
  have hj : denom h (I : ℂ) ≠ 0 := denom_ne_zero h I
  rw [archLift, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), im_smul_I hpos, sqrt_div_normSq, div_zpow, _root_.zpow_neg,
    div_eq_mul_inv]
  ring
end GroundTheory.Automorphic.GL2Classical
