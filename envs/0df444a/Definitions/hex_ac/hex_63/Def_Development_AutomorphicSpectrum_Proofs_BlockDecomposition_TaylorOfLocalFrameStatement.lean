-- Prove2me | Definitions.hex_ac.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrameStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrameStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:28:19.301758+00:00
-- url     : https://prove2.me/theorems/ac63ac97-39ca-57f6-9899-25d389d42623
-- title:
--   Taylor Of Local Frame Statement
-- statement:
--   Definitions and structural lemmas for Taylor Of Local Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TaylorOfLocalFrameStatement.lean

import Mathlib
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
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


