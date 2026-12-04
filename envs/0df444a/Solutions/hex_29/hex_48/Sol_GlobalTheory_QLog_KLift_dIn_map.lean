-- Prove2me | solution 1 for GlobalTheory.QLog.KLift.dIn_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:34.301723+00:00
-- url     : https://prove2.me/submissions/f02779fe-4ce6-46f4-b836-e9cbb7ed7f16

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}
namespace GlobalTheory.QLog.KLift
theorem _root_.solution (K : MvPowerSeries σ B) : DIn (⊤ : Ideal B) (map (algebraMap B Q) K) :=
  fun α i => ⟨(α i : B) * coeff α K, trivial, by rw [coeff_map, map_mul, map_natCast]⟩
end GlobalTheory.QLog.KLift
