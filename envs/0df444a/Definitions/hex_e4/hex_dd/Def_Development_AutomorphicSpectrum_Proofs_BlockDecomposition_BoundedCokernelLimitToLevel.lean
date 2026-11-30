-- Prove2me | Definitions.hex_e4.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedCokernelLimitToLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:47:21.853773+00:00
-- url     : https://prove2.me/theorems/e4dd34ac-6bfa-5157-8bc3-16cdb5ffdb16
-- title:
--   Bounded Cokernel Limit To Level
-- statement:
--   Definitions and structural lemmas for Bounded Cokernel Limit To Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundedCokernelLimitToLevel.lean

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
namespace GlobalTheory.CompanionTheory.TwCok
variable {W : Type} [CommRing W] {l : ℕ} {S S' : Sys.{1} W}
def conn (Q : LSeq l S S') (n : ℕ) (x : S.M n) : S'.lim :=
  ⟨fun a => Q.δ n a x, fun a => Q.δ_r n a x⟩
end GlobalTheory.CompanionTheory.TwCok


