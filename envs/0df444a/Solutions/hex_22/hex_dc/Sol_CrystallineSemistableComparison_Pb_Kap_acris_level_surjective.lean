-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.acris_level_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:49.294479+00:00
-- url     : https://prove2.me/submissions/2b81ccee-a0e4-4d8d-929c-25a676452853

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Theorems.hex_6d.hex_59.Thm_CrystallineSemistableComparison_Pb_Kap_acris_zero_surjective
import Theorems.hex_2b.hex_5e.Thm_CrystallineSemistableComparison_PAlg_mkAcr_surjective
import Theorems.hex_7e.hex_2f.Thm_GlobalTheory_CompanionTheory_PerfFil_GradedFiltration_mkAcr_surjective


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
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (n : ℕ) : Function.Surjective ((PAlg.base l).cris n) := by
  intro w
  obtain ⟨y, rfl⟩ := (PAlg.base l).mkAcr_surjective n w
  obtain ⟨z, rfl⟩ := acris_zero_surjective (l := l) y
  exact ⟨AdicCompletion.of _ _ z, (PAlg.base l).cris_of n z⟩
end CrystallineSemistableComparison.Pb.Kap
