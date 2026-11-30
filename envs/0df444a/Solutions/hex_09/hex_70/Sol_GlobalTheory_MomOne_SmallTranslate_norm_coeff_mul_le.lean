-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.norm_coeff_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:30.829204+00:00
-- url     : https://prove2.me/submissions/c1d38305-cacb-4e8f-9193-9dbdf67a541b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution (f g : ℂ_[q]⟦X⟧) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, i + j = n → ‖coeff i f * coeff j g‖ ≤ B) : ‖coeff n (f * g)‖ ≤ B := by
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB
  intro p hp
  exact h _ _ (by simpa using hp)
end GlobalTheory.MomOne.SmallTranslate
