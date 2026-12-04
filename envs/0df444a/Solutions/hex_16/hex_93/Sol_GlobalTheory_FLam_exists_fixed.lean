-- Prove2me | solution 1 for GlobalTheory.FLam.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:04:56.02151+00:00
-- url     : https://prove2.me/submissions/59cee81b-6ebe-42e0-be91-9a8f73741557

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxStep
import Definitions.hex_ee.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobenius
import Theorems.hex_25.hex_54.Thm_GlobalTheory_FixedPointApproximation_exists_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FLam
namespace GlobalTheory.FLam
theorem _root_.solution {B : Type} [CommRing B] (q : B) [h : IsAdicComplete (Ideal.span {q}) B]
    (σ : B →+* B) (hσ : σ q = q) (w : B) : ∃ c : B, c = -w + q * σ c := by
  first
  | exact @_root_.GlobalTheory.FixedPointApproximation.exists_fixed
  | exact _root_.GlobalTheory.FixedPointApproximation.exists_fixed
  | (apply _root_.GlobalTheory.FixedPointApproximation.exists_fixed <;> assumption)
  | (intros; apply _root_.GlobalTheory.FixedPointApproximation.exists_fixed <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FixedPointApproximation.exists_fixed <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FixedPointApproximation.exists_fixed ..)
end GlobalTheory.FLam
