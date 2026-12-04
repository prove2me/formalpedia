-- Prove2me | solution 1 for GlobalTheory.T.level_iota_algebraMap_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:41:04.635532+00:00
-- url     : https://prove2.me/submissions/c46ce87a-f1d2-4ef0-892d-5a0bf8f88881

import Mathlib
import Definitions.hex_79.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaAlgebraMapIntegers
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_26.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaAlgebraMapIntegersStatement
import Theorems.hex_0f.hex_c6.Thm_GlobalTheory_CompanionTheory_LatC_iota_algebraMap_OK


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ a : OK l K, (lev h k).ι (algebraMap (OK l K) (lev h k).A a) = algebraMap K (lev h k).B (a : K) := by
  first | exact @GlobalTheory.CompanionTheory.LatC.iota_algebraMap_OK | exact GlobalTheory.CompanionTheory.LatC.iota_algebraMap_OK | (intros; apply GlobalTheory.CompanionTheory.LatC.iota_algebraMap_OK <;> assumption)
end _root_.GlobalTheory.T
