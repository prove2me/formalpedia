-- Prove2me | Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:23:21.064225+00:00
-- url     : https://prove2.me/theorems/5d8b17b1-56ad-5b9a-8d5d-b8e3f23cad1d
-- title:
--   Extended Divided Powers
-- statement:
--   Definitions and structural lemmas for Extended Divided Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendedDividedPowers.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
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
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.PDMap
variable {B : Type} [CommRing B] {J : Ideal B}
end GlobalTheory.CompanionTheory.PDMap


