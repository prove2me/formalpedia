-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_mul_rpow_le_51ff2551a1a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:48:51.484637+00:00
-- url     : https://prove2.me/submissions/8f05c50b-cdfa-4f28-85d1-7548fc3a00fd

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
namespace GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
theorem _root_.solution {B x r c : ℝ} (hB : 0 < B) (hxB : x ≤ B ^ c) :
    x * B ^ (-(r + c)) ≤ B ^ (-r) := by
  rw [neg_add, Real.rpow_add hB, Real.rpow_neg hB.le c]
  have hc : 0 < B ^ c := Real.rpow_pos_of_pos hB c
  calc x * (B ^ (-r) * (B ^ c)⁻¹) = B ^ (-r) * (x / B ^ c) := by ring
    _ ≤ B ^ (-r) * 1 := by gcongr; exact (div_le_one hc).2 hxB
    _ = B ^ (-r) := mul_one _
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
