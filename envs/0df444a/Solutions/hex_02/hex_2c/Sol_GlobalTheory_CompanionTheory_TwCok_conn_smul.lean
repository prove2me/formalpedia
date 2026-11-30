-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwCok.conn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:51:16.383304+00:00
-- url     : https://prove2.me/submissions/b8089eaa-9cc0-46e0-8fff-940756f5328e

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatibleStatement
import Definitions.hex_e4.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwCok
variable {W : Type} [CommRing W] {l : ℕ} {S S' : Sys.{1} W}
namespace GlobalTheory.CompanionTheory.TwCok
theorem _root_.solution (Q : LSeq l S S') (n : ℕ) (s : W) (x : S.M n) :
    s • conn Q n x = conn Q n (s • x) := by
  apply Subtype.ext
  funext a
  simp [conn]
end GlobalTheory.CompanionTheory.TwCok
