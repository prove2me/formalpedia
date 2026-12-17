-- Prove2me | Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyLieEigenspaceFrameAtUniformisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyLieEigenspaceFrameAtUniformisationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:45:24.661537+00:00
-- url     : https://prove2.me/theorems/aa064c90-8726-5a7c-a22e-8a550611d2af
-- title:
--   Eventually Lie Eigenspace Frame At Uniformisation Statement
-- statement:
--   Definitions and structural lemmas for Eventually Lie Eigenspace Frame At Uniformisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyLieEigenspaceFrameAtUniformisationStatement.lean

import Mathlib
import Definitions.hex_aa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyLieEigenspaceFrameAtUniformisation
import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopChernDensityInvariantHolomorphicFrameChange
import Definitions.hex_36.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentEqOfSameModulusPoint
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
open scoped Matrix
open Filter Topology


