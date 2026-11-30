-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isUnit_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:11:05.264977+00:00
-- url     : https://prove2.me/submissions/e159470e-8858-4740-b131-5ba641e7bf95

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_f9.hex_df.Thm_GroundTheory_PAdicHodge_Robba_single_mul_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution (k : ℤ) {c : K} (hc : c ≠ 0) : IsUnit (single k c) := by
  have h : single k c * single (-k) c⁻¹ = 1 := by
    rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc, single_zero_one]
  exact ⟨⟨single k c, single (-k) c⁻¹, h, by rw [mul_comm]; exact h⟩, rfl⟩
end GroundTheory.PAdicHodge.Robba
