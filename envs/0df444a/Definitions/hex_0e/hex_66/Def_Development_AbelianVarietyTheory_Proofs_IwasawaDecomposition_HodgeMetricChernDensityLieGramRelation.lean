-- Prove2me | Definitions.hex_0e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricChernDensityLieGramRelation
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricChernDensityLieGramRelation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:48:15.742199+00:00
-- url     : https://prove2.me/theorems/0e661402-a82e-544e-9f71-2a81ced93000
-- title:
--   Hodge Metric Chern Density Lie Gram Relation
-- statement:
--   Definitions and structural lemmas for Hodge Metric Chern Density Lie Gram Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricChernDensityLieGramRelation.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopChernDensityInvariantHolomorphicFrameChangeStatement
import Definitions.hex_a5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDetStatement
import Definitions.hex_33.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainModelGramContDiffIsUnitStatement
import Definitions.hex_a5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityBoundedDomainModelEqMulOriginStatement
import Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityGrassmannRelationOriginZeroStatement
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentDimAndBaseDimStatement
import Definitions.hex_75.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeGramLocalModelAlgebraicChartHolomorphicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
namespace GlobalTheory.HodgeRelation
end GlobalTheory.HodgeRelation


