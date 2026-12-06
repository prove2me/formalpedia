-- Prove2me | Definitions.hex_18.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverIntersectionGradedVanishStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverIntersectionGradedVanishStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:32:10.050044+00:00
-- url     : https://prove2.me/theorems/18a0bfd8-e567-5bb0-818d-4f9dab5631ed
-- title:
--   Cover Intersection Graded Vanish Statement
-- statement:
--   Definitions and structural lemmas for Cover Intersection Graded Vanish Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverIntersectionGradedVanishStatement.lean

import Mathlib
import Definitions.hex_f7.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverIntersectionGradedVanish
import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w


