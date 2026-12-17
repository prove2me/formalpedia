-- Prove2me | Definitions.hex_5e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:38.975862+00:00
-- url     : https://prove2.me/theorems/5e8eebce-10d1-5a63-9be6-c24533f773f8
-- title:
--   Exp Coord Bound Local
-- statement:
--   Definitions and structural lemmas for Exp Coord Bound Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpCoordBoundLocal.lean

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPointStatement
import Definitions.hex_f9.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPointStatement
import Definitions.hex_63.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialMapOriginIdentityStatement
import Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeContinuousFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
open MonoidalCategory CartesianMonoidalCategory MonObj
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ExpChartMetric
end GlobalTheory.ExpChartMetric


