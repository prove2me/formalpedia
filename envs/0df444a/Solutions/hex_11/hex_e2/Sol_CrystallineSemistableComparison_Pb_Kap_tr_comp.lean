-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.tr_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:44:52.899467+00:00
-- url     : https://prove2.me/submissions/a68a35a1-7ff3-4b27-9b49-b49d564e1eb5

import Mathlib
import Definitions.hex_b4.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Definitions.hex_10.hex_ff.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RHofTrGen
import Theorems.hex_22.hex_dc.Thm_CrystallineSemistableComparison_Pb_Kap_acris_level_surjective
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution {m : ℕ} {L : Lev (per l K) m} {n : ℕ}
    (d₁ : RedIn (B.DD false (PAlg.base l) (n + 1)) (B.κb (okToOC l K) false (n + 1)) L.γ l (n + 1))
    (d₂ : RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
    (h₁ : ∀ c : Acris l, d₁.ρ ((PAlg.base l).cris (n + 1) c) = Ideal.Quotient.mk _ (L.lam c))
    (h₂ : ∀ c : Acris l, d₂.ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c)) (x : (PAlg.base l).Acr (n + 1)) :
    d₂.ρ ((PAlg.base l).red n.le_succ x) = lnMap (RingHom.id L.A) l n.le_succ (d₁.ρ x) := by
  obtain ⟨c, rfl⟩ := acris_level_surjective (l := l) (n + 1) x
  rw [B.red_cris, h₂, h₁]
  rfl
end CrystallineSemistableComparison.Pb.Kap
