-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.rHof_tr_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:49:58.884826+00:00
-- url     : https://prove2.me/submissions/561db73c-fb79-443d-9e7d-a422dbd50e9d

import Mathlib
import Definitions.hex_b4.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoFirstChernLaw
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Definitions.hex_10.hex_ff.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RhoActionCup_RHofTrGen
import Theorems.hex_11.hex_e2.Thm_CrystallineSemistableComparison_Pb_Kap_tr_comp
import Theorems.hex_29.hex_24.Thm_CrystallineSemistableComparison_Pb_Kap_tr_eq
import Theorems.hex_f2.hex_64.Thm_CrystallineSemistableComparison_Pb_Kap_pt_ok
import Theorems.hex_c0.hex_e8.Thm_CrystallineSemistableComparison_Pb_red_tr
import Theorems.hex_f0.hex_72.Thm_GlobalTheory_CompanionTheory_PerfFil_red_cris
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {m : ℕ} {L : Lev (per l K) m}
    (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
    (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c)) (M : Model l K) (s n j : ℕ)
    (x : M.Hc false (n + 1) j) :
    trM (QA L M s) none (l : L.A) n j (rHof d hc M s (n + 1) j x) = rHof d hc M s n j ((M.HS false j).r n x) := by
  exact ((congrArg (rHof d hc M s n j) (tr_eq M n j x)).trans
    (CrystallineSemistableComparison.Pb.red_tr (d (n + 1)) (d n) s {⊤} (trMor M n) ((PAlg.base l).cris (n + 1)) ((PAlg.base l).cris n)
      L.lam (hc (n + 1)) (hc n) (B.red_cris _ n.le_succ) (pt_ok M n) (tr_comp (d (n + 1)) (d n) (hc (n + 1)) (hc n))
      none j x)).symm
end CrystallineSemistableComparison.Pb.Kap
