-- Prove2me | Definitions.hex_5a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealComponentMemStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealComponentMemStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:52:19.014829+00:00
-- url     : https://prove2.me/theorems/5a4afb72-cbbb-58c1-adce-9f397094d1b2
-- title:
--   Homogeneous Ideal Component Mem Statement
-- statement:
--   Definitions and structural lemmas for Homogeneous Ideal Component Mem Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealComponentMemStatement.lean

import Mathlib
import Definitions.hex_e3.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealComponentMem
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


