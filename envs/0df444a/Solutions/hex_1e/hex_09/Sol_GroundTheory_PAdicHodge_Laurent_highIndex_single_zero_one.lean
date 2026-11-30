-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.highIndex_single_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:36.518811+00:00
-- url     : https://prove2.me/submissions/8fbbf0df-c2d1-4d9c-ad2e-14201ada4bde

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_8e.hex_78.Thm_GroundTheory_PAdicHodge_Laurent_domSet_single_zero_one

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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) :
    highIndex (Pi.single 0 (1 : K)) ρ = 0 := by
  rw [highIndex, domSet_single_zero_one hρ, csSup_singleton]
end GroundTheory.PAdicHodge.Laurent
