-- Prove2me | Definitions.hex_d2.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneVanishAboveDim
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneVanishAboveDim
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:49:03.633746+00:00
-- url     : https://prove2.me/theorems/d26f7bb5-7b04-5194-a431-15f7ba73f4e8
-- title:
--   Witt Level One Vanish Above Dim
-- statement:
--   Definitions and structural lemmas for Witt Level One Vanish Above Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittLevelOneVanishAboveDim.lean

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Definitions.hex_9f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishingStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.WittLevel.Van
end GlobalTheory.CompanionTheory.WittLevel.Van


