-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secToPowPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:39:24.695937+00:00
-- url     : https://prove2.me/submissions/ad8b86f0-0ab0-4bfe-850e-b2ccf6f6ebca

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_91.hex_a2.Thm_GlobalTheory_nonzeroLocus_chartSec_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : (lbPow L (m * n)).Sec) : nonzeroLocus (secToPowPow s) = nonzeroLocus s := nonzeroLocus_chartSec_id _ s fun _ j hy => ⟨fun _ => j, mem_powChart.2 hy⟩
end GlobalTheory
