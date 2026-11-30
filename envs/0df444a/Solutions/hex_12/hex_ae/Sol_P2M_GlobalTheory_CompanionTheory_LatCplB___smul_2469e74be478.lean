-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LatCplB___smul_2469e74be478
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:01:39.181394+00:00
-- url     : https://prove2.me/submissions/2da1a227-fbc0-4721-be8e-b7bdc15ffe18

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_04.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicCompleteL
import Theorems.hex_d1.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_LatCplB_smul_def__af0f5f05a0b0
import Theorems.hex_53.hex_e3.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCplB
open Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
namespace GlobalTheory.CompanionTheory.LatCplB
theorem _root_.solution (u : W) (x : A f ξ l M) : ι f ξ l M (u • x) = f u * ι f ξ l M x := by
  rw [smul_def', map_mul, ι_ofW]
end GlobalTheory.CompanionTheory.LatCplB
