-- Prove2me | Definitions.hex_c5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopPartHodgeMetricUniformisationImage
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopPartHodgeMetricUniformisationImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:31:33.540498+00:00
-- url     : https://prove2.me/theorems/c5af6d43-5bca-5873-a57f-b9df55d05fe8
-- title:
--   Chern Top Part Hodge Metric Uniformisation Image
-- statement:
--   Definitions and structural lemmas for Chern Top Part Hodge Metric Uniformisation Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernTopPartHodgeMetricUniformisationImage.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentBaseDimEqCmTypeCardMulPqStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationContinuousOnAnalyticAtChaStatement
import Definitions.hex_4b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityUniformisationChartChangeStatement
import Definitions.hex_73.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityHodgeMetricBoundedDomainStatement
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifDens
end GlobalTheory.UnifDens


