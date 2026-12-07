-- Prove2me | Definitions.hex_ce.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralEqIntersection
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralEqIntersection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:49:44.04248+00:00
-- url     : https://prove2.me/theorems/cebea7e7-79e1-5920-8c33-af150715e10d
-- title:
--   Chern Integral Eq Intersection
-- statement:
--   Definitions and structural lemmas for Chern Integral Eq Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralEqIntersection.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_0a.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralRandomSectionsStatement
import Definitions.hex_7f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeZeroCountEqIntersectionStatement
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
namespace GlobalTheory.CompanionTheory.ChernDegree
end GlobalTheory.CompanionTheory.ChernDegree


