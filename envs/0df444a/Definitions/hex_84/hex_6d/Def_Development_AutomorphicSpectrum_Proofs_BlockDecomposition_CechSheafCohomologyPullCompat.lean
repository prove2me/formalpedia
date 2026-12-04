-- Prove2me | Definitions.hex_84.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechSheafCohomologyPullCompat
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechSheafCohomologyPullCompat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:39.101053+00:00
-- url     : https://prove2.me/theorems/846d9f2d-50dc-5513-8bef-ab6e2fb1d0b2
-- title:
--   Cech Sheaf Cohomology Pull Compat
-- statement:
--   Definitions and structural lemmas for Cech Sheaf Cohomology Pull Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechSheafCohomologyPullCompat.lean

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_f0.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompatStatement
import Definitions.hex_77.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
namespace GlobalTheory.CompanionTheory.CechStep
end GlobalTheory.CompanionTheory.CechStep


