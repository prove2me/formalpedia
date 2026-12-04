-- Prove2me | solution 1 for GlobalTheory.T.level_system_transition_galois_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:17.029136+00:00
-- url     : https://prove2.me/submissions/977370c4-05ab-4715-871b-58b62a2743b5

import Mathlib
import Definitions.hex_bc.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisA
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_2f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisAStatement
import Theorems.hex_82.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_LatLevel_levSys_dA__A_ddc6ee2258a9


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M), ∀ m g a, (levSys h).dA m (((levSys h).L (m + 1)).σA g a) = ((levSys h).L m).σA g ((levSys h).dA m a) := by
  first | exact @GlobalTheory.CompanionTheory.LatLevel.levSys_dA_σA | exact GlobalTheory.CompanionTheory.LatLevel.levSys_dA_σA | (intros; apply GlobalTheory.CompanionTheory.LatLevel.levSys_dA_σA <;> assumption)
end _root_.GlobalTheory.T
