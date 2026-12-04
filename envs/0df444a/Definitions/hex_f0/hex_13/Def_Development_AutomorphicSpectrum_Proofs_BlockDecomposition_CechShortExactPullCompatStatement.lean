-- Prove2me | Definitions.hex_f0.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompatStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompatStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:35:11.073279+00:00
-- url     : https://prove2.me/theorems/f013cdb1-7a7b-5283-a212-c465c0dec6b0
-- title:
--   Cech Short Exact Pull Compat Statement
-- statement:
--   Definitions and structural lemmas for Cech Short Exact Pull Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechShortExactPullCompatStatement.lean

import Mathlib
import Definitions.hex_f3.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompat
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


