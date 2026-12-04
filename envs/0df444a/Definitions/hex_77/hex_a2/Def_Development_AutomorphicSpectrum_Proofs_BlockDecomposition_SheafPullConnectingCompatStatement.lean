-- Prove2me | Definitions.hex_77.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompatStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompatStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:32.999353+00:00
-- url     : https://prove2.me/theorems/77a2d1f9-834c-58ae-8abc-fc24b02695d3
-- title:
--   Sheaf Pull Connecting Compat Statement
-- statement:
--   Definitions and structural lemmas for Sheaf Pull Connecting Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SheafPullConnectingCompatStatement.lean

import Mathlib
import Definitions.hex_48.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompat
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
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


