-- Prove2me | Definitions.hex_a6.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:37:39.480177+00:00
-- url     : https://prove2.me/theorems/a6484dd0-198b-5ead-8355-6c81ef51234a
-- title:
--   Twisting Sheaf Base Change
-- statement:
--   Definitions and structural lemmas for Twisting Sheaf Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistingSheafBaseChange.lean

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.ConeTwistingSheaf
attribute [local instance] MvPolynomial.gradedAlgebra
end GlobalTheory.CompanionTheory.ConeTwistingSheaf


