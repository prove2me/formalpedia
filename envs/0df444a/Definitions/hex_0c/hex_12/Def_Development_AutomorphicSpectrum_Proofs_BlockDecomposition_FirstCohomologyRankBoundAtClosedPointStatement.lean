-- Prove2me | Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyRankBoundAtClosedPointStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyRankBoundAtClosedPointStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T13:24:36.916279+00:00
-- url     : https://prove2.me/theorems/0c12e044-031c-5a6d-a0f9-3b896c3c11d9
-- title:
--   First Cohomology Rank Bound At Closed Point Statement
-- statement:
--   Definitions and structural lemmas for First Cohomology Rank Bound At Closed Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FirstCohomologyRankBoundAtClosedPointStatement.lean

import Mathlib
import Definitions.hex_10.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyRankBoundAtClosedPoint
import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_f3.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMulTrInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.FewEq
open GlobalTheory.AbLaw (rs)


