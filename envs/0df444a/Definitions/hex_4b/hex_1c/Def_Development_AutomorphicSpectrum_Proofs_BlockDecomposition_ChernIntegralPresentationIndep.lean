-- Prove2me | Definitions.hex_4b.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationIndep
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:29:23.595866+00:00
-- url     : https://prove2.me/theorems/4b1cd846-d24f-59a1-bdfd-e411574931cd
-- title:
--   Chern Integral Presentation Indep
-- statement:
--   Definitions and structural lemmas for Chern Integral Presentation Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernIntegralPresentationIndep.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_22.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralWeightIndepStatement
import Definitions.hex_2a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationTransferStatement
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
namespace GlobalTheory.CompanionTheory.ChernMass
end GlobalTheory.CompanionTheory.ChernMass


