-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_eq_of_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:56:17.188515+00:00
-- url     : https://prove2.me/submissions/933d8182-ee8f-40cb-b57b-2ba033fd319d

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_56.hex_d6.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_support
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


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
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hs : ∀ n, n < L ∨ H < n → P n = 0) {N : ℤ}
    (hdom : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P N‖ * τ ^ N) : gaussNorm P τ = ‖P N‖ * τ ^ N :=
  le_antisymm (gaussNorm_le hdom) ((convergesAt_of_support hs τ).le_gaussNorm N)
end GroundTheory.PAdicHodge.Laurent
