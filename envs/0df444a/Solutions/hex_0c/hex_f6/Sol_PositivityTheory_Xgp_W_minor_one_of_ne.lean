-- Prove2me | solution 1 for PositivityTheory.Xgp.W.minor_one_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:44:18.354797+00:00
-- url     : https://prove2.me/submissions/f901820a-cd2b-4b85-a1d6-b2ead4ead947

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_zero_of_row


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
variable {R : Type} [CommRing R]
namespace PositivityTheory.Xgp.W
theorem _root_.solution {I J : Finset (Fin N)} {a : Fin N} (ha : a ∈ I) (hb : a ∉ J) :
    minorIJ (1 : Matrix (Fin N) (Fin N) R) I J = 0 :=
  minorIJ_eq_zero_of_row _ ha fun c hc => Matrix.one_apply_ne fun e => hb (e ▸ hc)
end PositivityTheory.Xgp.W
