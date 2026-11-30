-- Prove2me | Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:54.051112+00:00
-- url     : https://prove2.me/theorems/2ad7164f-5840-5332-b119-0a0578c57173
-- title:
--   Idempotent Sum Injective
-- statement:
--   Definitions and structural lemmas for Idempotent Sum Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
namespace GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.FixInj


