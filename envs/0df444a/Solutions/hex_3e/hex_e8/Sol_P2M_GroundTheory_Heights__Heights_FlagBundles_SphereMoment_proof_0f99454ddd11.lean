-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_proof_0f99454ddd11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:26:09.658327+00:00
-- url     : https://prove2.me/submissions/ab8a6875-df90-46fb-9129-0f4e7ad49b39

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_95.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereMoment
import Theorems.hex_f3.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_moment_19f65f0707ad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereMoment
theorem _root_.solution (h0 : SphereHeightUniform.Statement) : SphereMoment.Statement := by
  intro a m
  refine ⟨?_, ?_⟩
  · rw [SphereMoment.moment h0, pow_succ, pow_mul]
    have h2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    norm_num
    field_simp
  · rw [SphereMoment.moment h0, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
    norm_num
end SphereMoment
end GroundTheory.Heights₂.Heights.FlagBundles
