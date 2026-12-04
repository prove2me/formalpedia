-- Prove2me | Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:48:32.115238+00:00
-- url     : https://prove2.me/theorems/bb54a49c-d126-559f-a838-ab2e71ee6b93
-- title:
--   Lift Quasi Logarithm Along Pd Thickening
-- statement:
--   Definitions and structural lemmas for Lift Quasi Logarithm Along Pd Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftQuasiLogarithmAlongPdThickening.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.QLog.KLift
section Alg
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
end Alg
end GlobalTheory.QLog.KLift
namespace GlobalTheory.QLog.KLift
section Ideal
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}
end Ideal
end GlobalTheory.QLog.KLift
namespace GlobalTheory.QLog.KLift
section Frame
variable {p : ℕ} [hp : Fact p.Prime] {B O Q C : Type} [CommRing B] [CommRing Q] [CommRing O]
  [Algebra B Q] [CommRing C] [Algebra O C] {θ : B →+* O} (F : IsFrame p Q θ)
  (G : IsFrame p C (RingHom.id O)) {Θ : Q →+* C}
  (hΘ : ∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b))
end Frame
end GlobalTheory.QLog.KLift
namespace GlobalTheory.QLog.KLift
end GlobalTheory.QLog.KLift


