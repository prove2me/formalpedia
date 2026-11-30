-- Prove2me | Definitions.hex_e9.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialMemRangeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialMemRangeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:54.035966+00:00
-- url     : https://prove2.me/theorems/e9148fab-b6cd-5589-96d3-d97d99d08a87
-- title:
--   Torus Monomial Mem Range Statement
-- statement:
--   Definitions and structural lemmas for Torus Monomial Mem Range Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialMemRangeStatement.lean

import Mathlib
import Definitions.hex_7d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialMemRange
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra


