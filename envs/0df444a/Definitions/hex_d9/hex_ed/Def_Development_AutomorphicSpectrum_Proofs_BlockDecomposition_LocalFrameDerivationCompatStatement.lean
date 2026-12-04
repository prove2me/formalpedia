-- Prove2me | Definitions.hex_d9.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameDerivationCompatStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameDerivationCompatStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T04:40:54.654591+00:00
-- url     : https://prove2.me/theorems/d9ed4a8e-d623-5f9a-925c-fe15d83af979
-- title:
--   Local Frame Derivation Compat Statement
-- statement:
--   Definitions and structural lemmas for Local Frame Derivation Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFrameDerivationCompatStatement.lean

import Mathlib
import Definitions.hex_55.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameDerivationCompat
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


