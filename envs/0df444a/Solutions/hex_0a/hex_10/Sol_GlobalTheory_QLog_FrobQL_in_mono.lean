-- Prove2me | solution 1 for GlobalTheory.QLog.FrobQL.in_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:47:10.052408+00:00
-- url     : https://prove2.me/submissions/fb3d37e8-8c5d-45dc-96f1-fb2af52c4bcf

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_cc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubInStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_17.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogLiftPdivGroupFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.FrobQL
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]
namespace GlobalTheory.QLog.FrobQL
theorem _root_.solution {σ : Type} {N N' : Ideal B} (h : N ≤ N') {f : MvPowerSeries σ Q} (hf : In N f) :
    In N' f := fun α => by
  obtain ⟨a, ha, e⟩ := hf α
  exact ⟨a, h ha, e⟩
end GlobalTheory.QLog.FrobQL
