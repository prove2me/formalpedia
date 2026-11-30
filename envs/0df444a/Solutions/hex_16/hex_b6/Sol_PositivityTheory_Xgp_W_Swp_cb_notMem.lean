-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.cb_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:11.654713+00:00
-- url     : https://prove2.me/submissions/291b8475-c5aa-4d16-8922-891fd0029a9a

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_1c.hex_76.Thm_PositivityTheory_Xgp_W_Swp_le_ca
import Theorems.hex_84.hex_ab.Thm_PositivityTheory_Xgp_W_Swp_lt_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
open PositivityTheory.Xgp.W.Swp
variable {a b ca cb : Fin N} (s : Swp N j a b ca cb)
include s
namespace PositivityTheory.Xgp.W.Swp
theorem _root_.solution : cb ∉ stepCols N j a := fun h => absurd (s.le_ca _ h) (not_le.2 s.lt_cb)
end PositivityTheory.Xgp.W.Swp
