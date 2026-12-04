-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.leadE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:56:32.639209+00:00
-- url     : https://prove2.me/submissions/ea243852-4323-444f-989d-eb9cd32df2c5

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (a q : ℕ) (z : Zf K n a) : leadE K a q z = (colH K q).cls (leadC K a q z) (leadC_mem K a q z) := rfl
end GlobalTheory.CompanionTheory.CechSerre
