-- Prove2me | Definitions.hex_79.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeMetricBoundedDomain
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeMetricBoundedDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:41:47.360194+00:00
-- url     : https://prove2.me/theorems/79cc0f01-c0bb-5f84-8872-c85c9eb3ac88
-- title:
--   Point Class Density Hodge Metric Bounded Domain
-- statement:
--   Definitions and structural lemmas for Point Class Density Hodge Metric Bounded Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointClassDensityHodgeMetricBoundedDomain.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ad.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopDensityModelMetricOriginStatement
import Definitions.hex_a6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityBoundedDomainInvariantStatement
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeUniformisationEqModelStatement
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
open MeasureTheory Formalism.DegreeFormula GlobalTheory.TrueCx
namespace GlobalTheory.UnifDens
end GlobalTheory.UnifDens


