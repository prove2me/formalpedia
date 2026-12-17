-- Prove2me | Definitions.hex_2d.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPolynomialGrowthStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPolynomialGrowthStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:53:37.283678+00:00
-- url     : https://prove2.me/theorems/2d38d912-7a37-5596-9b2d-77b7127d0694
-- title:
--   Chern Integral Polynomial Growth Statement
-- statement:
--   Definitions and structural lemmas for Chern Integral Polynomial Growth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPolynomialGrowthStatement.lean

import Mathlib
import Definitions.hex_a0.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPolynomialGrowth
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel


