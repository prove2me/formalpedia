-- Prove2me | Definitions.hex_0b.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntersectionNumberPolynomialStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntersectionNumberPolynomialStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:47:49.309175+00:00
-- url     : https://prove2.me/theorems/0b3f3675-bf16-59d4-a0a9-30bedc91f460
-- title:
--   Intersection Number Polynomial Statement
-- statement:
--   Definitions and structural lemmas for Intersection Number Polynomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntersectionNumberPolynomialStatement.lean

import Mathlib
import Definitions.hex_57.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntersectionNumberPolynomial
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


