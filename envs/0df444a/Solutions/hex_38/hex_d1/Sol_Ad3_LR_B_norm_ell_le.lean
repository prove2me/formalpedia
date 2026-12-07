-- Prove2me | solution 1 for Ad3.LR.B.norm_ell_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:05.954296+00:00
-- url     : https://prove2.me/submissions/64798666-70c3-44c4-a0ae-2035159b1a17

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_71.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_MatrixMulApply
import Theorems.hex_32.hex_fe.Thm_Ad3_LR_B_ell_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
namespace Ad3.LR.B
theorem _root_.solution (M : M3) (i j : Fin 3) : ‖ell M i j‖ ≤ ‖mul3‖ * ‖minv M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun m => ?_
  have h1 : ‖ell M i j m‖ = ‖mul3 (minv M) m i j‖ := by
    rw [ell_apply, Complex.norm_real]; rfl
  rw [h1]
  calc ‖mul3 (minv M) m i j‖ ≤ ‖mul3 (minv M) m i‖ := norm_le_pi_norm _ j
    _ ≤ ‖mul3 (minv M) m‖ := norm_le_pi_norm _ i
    _ ≤ ‖mul3 (minv M)‖ * ‖m‖ := (mul3 (minv M)).le_opNorm m
    _ ≤ ‖mul3‖ * ‖minv M‖ * ‖m‖ := by gcongr; exact mul3.le_opNorm _
end Ad3.LR.B
