-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_secToPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:11.076322+00:00
-- url     : https://prove2.me/submissions/3be8c590-c0e0-40be-be2a-9efe580fffaf

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_60.hex_fd.Thm_GlobalTheory_nonzeroLocus_powSecMk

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
variable {L : LB X} {l m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : L.Sec) (hn : 1 ≤ n) : nonzeroLocus (secToPow s n) = nonzeroLocus s := by
  unfold secToPow
  rw [nonzeroLocus_powSecMk]
  exact iSup_congr fun i => X.basicOpen_pow (s.f i) hn
end GlobalTheory
