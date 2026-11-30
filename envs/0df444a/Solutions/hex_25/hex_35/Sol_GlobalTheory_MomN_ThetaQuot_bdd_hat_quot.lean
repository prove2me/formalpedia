-- Prove2me | solution 1 for GlobalTheory.MomN.ThetaQuot.bdd_hat_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:41:37.502476+00:00
-- url     : https://prove2.me/submissions/1578ddfc-b359-4ce4-ae07-6fe3ba60e3b5

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPoles
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegral
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_b5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOne
import Theorems.hex_2e.hex_d1.Thm_GlobalTheory_MomOne_EllBdd_bdd_hat_of_ell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate Topology
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.ThetaQuot
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomN.ThetaQuot
theorem _root_.solution (M : Mdl q) (ℓ : ℂ_[q]⟦X⟧) (hC : M.Chart ℓ) (F H : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hH : Differentiable ℂ H) (h0 : H 0 ≠ 0)
    (hper : ∀ l ∈ M.L.lattice, ∀ z, F (z + l) / H (z + l) = F z / H z)
    (hz : ∀ p, H p = 0 → ¬ M.Small p) :
    Bdd (hat M.ι ℓ fun z => F z / H z) := by
  refine EllBdd.bdd_hat_of_ell q M ℓ _ hC ⟨fun z => ?_, hper⟩ ((hF.analyticAt 0).div (hH.analyticAt 0) h0)
    fun p hp => hz p ?_
  · exact (hF.analyticAt z).meromorphicAt.div (hH.analyticAt z).meromorphicAt
  · by_contra hne
    exact absurd hp (not_lt.2 ((hF.analyticAt p).div (hH.analyticAt p) hne).meromorphicOrderAt_nonneg)
end GlobalTheory.MomN.ThetaQuot
