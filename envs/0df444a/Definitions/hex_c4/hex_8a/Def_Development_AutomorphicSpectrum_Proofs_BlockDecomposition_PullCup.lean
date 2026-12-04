-- Prove2me | Definitions.hex_c4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:41:54.013387+00:00
-- url     : https://prove2.me/theorems/c48aec4c-acd7-5e9e-b933-c9b5976bd6e6
-- title:
--   Pull Cup
-- statement:
--   Definitions and structural lemmas for Pull Cup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullCup.lean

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
namespace GlobalTheory.CompanionTheory.CupBeta
open CrystallineSemistableComparison.CH
universe w u v u' v'
end GlobalTheory.CompanionTheory.CupBeta


