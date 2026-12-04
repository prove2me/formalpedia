-- Prove2me | Definitions.hex_ac.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralRandomSections
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralRandomSections
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:48:39.513875+00:00
-- url     : https://prove2.me/theorems/ac29aea1-a3b2-5847-b21d-0f9d164393c8
-- title:
--   Chern Integral Random Sections
-- statement:
--   Definitions and structural lemmas for Chern Integral Random Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralRandomSections.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JoinCol
import Definitions.hex_29.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaussianWeightTotalMassStatement
import Definitions.hex_63.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaCompactDisjointRefinementStatement
import Definitions.hex_f3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalZeroCountStatement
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel GlobalTheory.CompanionTheory.FSCrofton
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.FSCrofton
end GlobalTheory.CompanionTheory.FSCrofton


