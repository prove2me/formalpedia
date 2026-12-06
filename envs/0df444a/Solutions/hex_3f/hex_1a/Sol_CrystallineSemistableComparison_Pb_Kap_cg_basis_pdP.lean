-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.cg_basis_pdP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:41:24.097732+00:00
-- url     : https://prove2.me/submissions/4adfb235-b84b-450d-933d-e69ba2812247

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_97.hex_c3.Thm_CrystallineSemistableComparison_Pb_Kap_DividedPowerIdealFacts_dividedPowerFiltration_le_map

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
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {m : ℕ}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution {L : Lev R m} (hL : L.Good) : pdP L.γB m = ⊥ := by
  have h := DividedPowerIdealFacts.dividedPowerFiltration_le_map L.γ L.γB L.ι hL.ι_dp hL.IB_eq m
  rw [(hL.lat m le_rfl).tf.nil, Ideal.map_bot] at h
  exact le_bot_iff.1 h
end CrystallineSemistableComparison.Pb.Kap
