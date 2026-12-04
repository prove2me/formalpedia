-- Prove2me | solution 1 for GlobalTheory.T.level_ideal_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:36:30.187483+00:00
-- url     : https://prove2.me/submissions/e3e9e2ea-507d-45d4-a02a-fba05f6ba218

import Mathlib
import Definitions.hex_b7.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIdealEqMap
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_66.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIdealEqMapStatement
import Theorems.hex_d1.hex_c3.Thm_GlobalTheory_CompanionTheory_LatC_lev_IB_eq_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), (lev h k).IB = (lev h k).I.map (lev h k).ι := by
  first | exact @GlobalTheory.CompanionTheory.LatC.lev_IB_eq_map | exact GlobalTheory.CompanionTheory.LatC.lev_IB_eq_map | (intros; apply GlobalTheory.CompanionTheory.LatC.lev_IB_eq_map <;> assumption)
end _root_.GlobalTheory.T
