-- Prove2me | Definitions.hex_a6.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:50:15.425853+00:00
-- url     : https://prove2.me/theorems/a69a0472-294b-5551-9ceb-b8486b491dda
-- title:
--   Witt Acris Flat Statement
-- statement:
--   Definitions and structural lemmas for Witt Acris Flat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlatStatement.lean

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlat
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


