-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.outRem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:24:01.760105+00:00
-- url     : https://prove2.me/submissions/b3babb47-0073-4017-bace-9577b7bf9490

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_f9.hex_01.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_snd_support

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
theorem _root_.solution (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPH : P H ≠ 0) (hLH : L ≤ H)
    (j : ℤ) (hj : j < L ∨ H - 1 < j) : outRem P H h j = 0 := by
  unfold outRem
  exact (tsum_congr fun k => by rw [outDiv_snd_support hs hPH hLH k j hj, mul_zero]).trans tsum_zero
end GroundTheory.PAdicHodge.Laurent
