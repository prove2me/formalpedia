-- Prove2me | Definitions.hex_73.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeMetricBoundedDomainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeMetricBoundedDomainStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:41.984927+00:00
-- url     : https://prove2.me/theorems/73a5e375-3011-5b76-ab05-702a60418425
-- title:
--   Point Class Density Hodge Metric Bounded Domain Statement
-- statement:
--   Definitions and structural lemmas for Point Class Density Hodge Metric Bounded Domain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointClassDensityHodgeMetricBoundedDomainStatement.lean

import Mathlib
import Definitions.hex_79.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeMetricBoundedDomain
import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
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


