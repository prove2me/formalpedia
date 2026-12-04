-- Prove2me | Definitions.hex_12.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulFil
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulFil
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:47:58.7033+00:00
-- url     : https://prove2.me/theorems/128b2dd5-1432-528e-bb1a-66796c980e58
-- title:
--   Smul Fil
-- statement:
--   Definitions and structural lemmas for Smul Fil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulFil.lean

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
universe w v u
namespace GlobalTheory.CompanionTheory.BetaFil
open CrystallineSemistableComparison.CH CrystallineSemistableComparison.CechClassBoundaries
end GlobalTheory.CompanionTheory.BetaFil


