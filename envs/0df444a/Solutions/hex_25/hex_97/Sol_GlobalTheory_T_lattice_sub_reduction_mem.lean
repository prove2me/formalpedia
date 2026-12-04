-- Prove2me | solution 1 for GlobalTheory.T.lattice_sub_reduction_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:03:08.299027+00:00
-- url     : https://prove2.me/submissions/9d295ed8-2122-4c08-b1bb-514853880780

import Mathlib
import Definitions.hex_26.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMem
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_ee.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMemStatement
import Theorems.hex_b3.hex_ff.Thm_GlobalTheory_CompanionTheory_LatLevel_dk_mem_sub
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (M k : ℕ), ∀ x ∈ Lat.sub (Lat.fk l (k + 1)) (xi0 l) l M, Lat.dk l k x ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  first | exact @GlobalTheory.CompanionTheory.LatLevel.dk_mem_sub | exact GlobalTheory.CompanionTheory.LatLevel.dk_mem_sub | (intros; apply GlobalTheory.CompanionTheory.LatLevel.dk_mem_sub <;> assumption)
end _root_.GlobalTheory.T
