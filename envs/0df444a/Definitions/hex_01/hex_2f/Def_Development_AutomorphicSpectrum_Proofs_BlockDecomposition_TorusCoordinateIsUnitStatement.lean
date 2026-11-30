-- Prove2me | Definitions.hex_01.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusCoordinateIsUnitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusCoordinateIsUnitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:52:11.119651+00:00
-- url     : https://prove2.me/theorems/012fb2a9-3f77-5093-8b12-19cb315307e1
-- title:
--   Torus Coordinate Is Unit Statement
-- statement:
--   Definitions and structural lemmas for Torus Coordinate Is Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusCoordinateIsUnitStatement.lean

import Mathlib
import Definitions.hex_10.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusCoordinateIsUnit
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


