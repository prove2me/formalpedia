-- Prove2me | solution 1 for GlobalTheory.QLog.KLift.formalGroupLawCoboundaryTwo_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:37.002214+00:00
-- url     : https://prove2.me/submissions/0723cb26-7b84-408f-860f-6ec80f73f17d

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_02.hex_4e.Thm_GlobalTheory_QLog_KLift_powerSeriesEvalTwoGroups_sub
import Theorems.hex_be.hex_2f.Thm_GlobalTheory_QLog_KLift_const_op
import Theorems.hex_65.hex_5d.Thm_GlobalTheory_CobLin_powerSeriesEvalTwoGroups_sub
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_Katz_CobCob_powerSeriesEvalTwoGroups_sub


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
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
namespace GlobalTheory.QLog.KLift
theorem _root_.solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : ∀ i, constantCoeff (μ i) = 0)
    (a b : MvPowerSeries (Fin d ⊕ Fin d) R) : cob2 μ (a - b) = cob2 μ a - cob2 μ b := by
  have h1 : ∀ i, constantCoeff ((x1 : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R) i) = 0 :=
    fun _ => constantCoeff_X _
  have h2 : ∀ i, constantCoeff ((x2 : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R) i) = 0 :=
    fun _ => constantCoeff_X _
  have h3 : ∀ i, constantCoeff ((x3 : Fin d → MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R) i) = 0 :=
    fun _ => constantCoeff_X _
  unfold cob2
  rw [powerSeriesEvalTwoGroups_sub a b _ _ h2 h3, powerSeriesEvalTwoGroups_sub a b _ _ (const_op μ hμ _ _ h1 h2) h3,
    powerSeriesEvalTwoGroups_sub a b _ _ h1 (const_op μ hμ _ _ h2 h3), powerSeriesEvalTwoGroups_sub a b _ _ h1 h2]
  ring
end GlobalTheory.QLog.KLift
