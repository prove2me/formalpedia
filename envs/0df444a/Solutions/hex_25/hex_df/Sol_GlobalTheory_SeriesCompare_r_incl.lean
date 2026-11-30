-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.r_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:31:54.566126+00:00
-- url     : https://prove2.me/submissions/2e87576e-b7d8-4cf4-88ac-7a19c1b995a6

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}
namespace GlobalTheory.SeriesCompare
theorem _root_.solution (mt : Match N N' n) {k m L : ℕ} (hL : L = k * m) (hm : m ≠ 0) (p : N.QT k) (p' : N'.QT k) (q : N.QT L)
    (q' : N'.QT L) (a : q.1.1 = p.1.1 ^ m) (b : q.1.2 = p.1.2) (c : q'.1.1 = p'.1.1 ^ m) (d : q'.1.2 = p'.1.2) :
    mt.r k p p' ↔ mt.r L q q' := by
  subst hL
  exact mt.incl k m p p' q q' hm a b c d
end GlobalTheory.SeriesCompare
