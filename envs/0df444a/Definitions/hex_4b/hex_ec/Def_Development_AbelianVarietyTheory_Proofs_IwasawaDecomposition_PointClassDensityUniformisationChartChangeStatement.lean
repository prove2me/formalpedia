-- Prove2me | Definitions.hex_4b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityUniformisationChartChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityUniformisationChartChangeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:56:17.890716+00:00
-- url     : https://prove2.me/theorems/4bec2334-1e9f-5b75-a9d4-bf89c0c628b3
-- title:
--   Point Class Density Uniformisation Chart Change Statement
-- statement:
--   Definitions and structural lemmas for Point Class Density Uniformisation Chart Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointClassDensityUniformisationChartChangeStatement.lean

import Mathlib
import Definitions.hex_36.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointClassDensityUniformisationChartChange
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


