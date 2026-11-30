-- Prove2me | solution 1 for PositivityTheory.Xgp.W.Swp.le_ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:24.465793+00:00
-- url     : https://prove2.me/submissions/df0f1192-23cc-4d0c-8864-c993516c041d

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_90.hex_a3.Thm_PositivityTheory_Xgp_W_mem_stepCols
import Theorems.hex_40.hex_38.Thm_PositivityTheory_Xgp_W_Swp_ca_val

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
theorem _root_.solution (c : Fin N) (hc : c ∈ stepCols N j a) : c ≤ ca := by
  have := s.ca_val; rw [mem_stepCols] at hc; show (c : ℕ) ≤ ca; omega
end PositivityTheory.Xgp.W.Swp
