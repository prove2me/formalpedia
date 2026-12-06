-- Prove2me | Definitions.hex_fe.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonReductionCompat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittComparisonReductionCompat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:10:59.037707+00:00
-- url     : https://prove2.me/theorems/fe638db9-59fd-59b1-9432-09d416300434
-- title:
--   Witt Comparison Reduction Compat
-- statement:
--   Definitions and structural lemmas for Witt Comparison Reduction Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittComparisonReductionCompat.lean

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.CrisBaseChange
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
end GlobalTheory.CompanionTheory.CrisBaseChange


