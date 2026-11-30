-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.UCauchy.tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:09:07.658234+00:00
-- url     : https://prove2.me/submissions/f6d72bec-7b58-4664-97b9-cb0213ef1c7f

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed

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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
variable {x : ℕ → ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
namespace UCauchy
theorem _root_.solution (hρ : 0 < ρ) (h : UCauchy x ρ) (n : ℤ) :
    Tendsto (fun k => x k n) atTop (𝓝 (limSeq x n)) := by
  have hc : CauchySeq fun k => x k n := by
    refine NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun k => lt_of_lt_of_le he
      (norm_nonneg _), fun ε hε => ?_⟩
    have hρn : 0 < ρ ^ n := zpow_pos hρ n
    obtain ⟨K₀, hK⟩ := h (ε / 2 * ρ ^ n) (by positivity)
    filter_upwards [eventually_ge_atTop K₀] with j hj
    have := hK j hj n
    have : ‖x (j + 1) n - x j n‖ ≤ ε / 2 := le_of_mul_le_mul_right (by linarith) hρn
    linarith
  exact hc.tendsto_limUnder
end UCauchy
end GroundTheory.PAdicHodge.Laurent
