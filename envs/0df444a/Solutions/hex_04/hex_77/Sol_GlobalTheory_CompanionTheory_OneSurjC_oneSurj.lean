-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.oneSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:01.886493+00:00
-- url     : https://prove2.me/submissions/83330b1b-3375-42f3-978c-954301b11a81

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_CompanionTheory_OneSurjC_surjS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution : OneSurj := by
  intro R _ ι _ A B m a hA hB oA oB σ h1 h2 n
  exact surjS m a hA hB oA oB σ h1 (fun h => h2 h) n
end GlobalTheory.CompanionTheory.OneSurjC
