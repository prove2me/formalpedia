-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.outQuot_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:23.425489+00:00
-- url     : https://prove2.me/submissions/b2fb86e7-ec1f-45f5-850b-b5433ca47a20

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_84.hex_06.Thm_GroundTheory_PAdicHodge_Laurent_norm_outDiv_fst_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
variable {h : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (hh : ConvergesAt h τ) (j : ℤ) :
    ‖outQuot P H h j‖ * τ ^ j * (‖P H‖ * τ ^ H) ≤ gaussNorm h τ := by
  have hPH' : 0 < ‖P H‖ := norm_pos_iff.2 hPH
  have hc : 0 < τ ^ j * (‖P H‖ * τ ^ H) := by positivity
  rw [mul_assoc, ← le_div_iff₀ hc]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (gaussNorm_nonneg hτ) hc.le) fun k => ?_
  exact (norm_outDiv_fst_le hτ hPH hout k j).trans
    (div_le_div_of_nonneg_right (hh.le_gaussNorm _) hc.le)
end GroundTheory.PAdicHodge.Laurent
