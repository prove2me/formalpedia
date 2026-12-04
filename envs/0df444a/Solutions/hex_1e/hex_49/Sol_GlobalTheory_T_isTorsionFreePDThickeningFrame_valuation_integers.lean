-- Prove2me | solution 1 for GlobalTheory.T.isTorsionFreePDThickeningFrame_valuation_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:15:47.025048+00:00
-- url     : https://prove2.me/submissions/eb8eb66c-5717-46a8-b22f-5f5ba9617794

import Mathlib
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegersStatement
import Theorems.hex_2f.hex_ee.Thm_GlobalTheory_FrameIntegers_isFrame_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → IsFrame p C (RingHom.id O) := by
  first | exact @GlobalTheory.FrameIntegers.isFrame_integers | exact GlobalTheory.FrameIntegers.isFrame_integers | (intros; apply GlobalTheory.FrameIntegers.isFrame_integers <;> assumption)
end _root_.GlobalTheory.T
