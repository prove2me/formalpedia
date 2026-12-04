-- Prove2me | solution 1 for GlobalTheory.BasisTrans.in_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:52:01.746008+00:00
-- url     : https://prove2.me/submissions/a0ee136d-b4c7-4bbd-b8ca-f89b190e8092

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmBasisTransitionMatricesInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.BasisTrans
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}
namespace GlobalTheory.BasisTrans
theorem _root_.solution (c : B) {g : MvPowerSeries σ Q} (hg : In (⊤ : Ideal B) g) :
    In (⊤ : Ideal B) (algebraMap B Q c • g) := fun α => by
  obtain ⟨a, -, ha⟩ := hg α
  exact ⟨c * a, trivial, by rw [coeff_smul, ha, map_mul]⟩
end GlobalTheory.BasisTrans
