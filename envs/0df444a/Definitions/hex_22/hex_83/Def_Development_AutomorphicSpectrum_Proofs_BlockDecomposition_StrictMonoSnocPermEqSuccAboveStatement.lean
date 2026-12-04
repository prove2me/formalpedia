-- Prove2me | Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictMonoSnocPermEqSuccAboveStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictMonoSnocPermEqSuccAboveStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:27:31.964003+00:00
-- url     : https://prove2.me/theorems/228345e1-be2d-5784-9cc6-b485774f5082
-- title:
--   Strict Mono Snoc Perm Eq Succ Above Statement
-- statement:
--   Definitions and structural lemmas for Strict Mono Snoc Perm Eq Succ Above Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictMonoSnocPermEqSuccAboveStatement.lean

import Mathlib
import Definitions.hex_c5.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictMonoSnocPermEqSuccAbove
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)


