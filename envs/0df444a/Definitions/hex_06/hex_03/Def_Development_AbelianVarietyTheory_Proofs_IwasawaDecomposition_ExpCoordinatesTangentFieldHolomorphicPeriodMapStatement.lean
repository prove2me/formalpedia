-- Prove2me | Definitions.hex_06.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordinatesTangentFieldHolomorphicPeriodMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordinatesTangentFieldHolomorphicPeriodMapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:55:45.392479+00:00
-- url     : https://prove2.me/theorems/06031d35-b484-594b-884c-e8db4e54f739
-- title:
--   Exp Coordinates Tangent Field Holomorphic Period Map Statement
-- statement:
--   Definitions and structural lemmas for Exp Coordinates Tangent Field Holomorphic Period Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpCoordinatesTangentFieldHolomorphicPeriodMapStatement.lean

import Mathlib
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordinatesTangentFieldHolomorphicPeriodMap
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_43.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFrames
import Definitions.hex_39.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExponentialModelFiberOfUniformisationExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ArcQ
open scoped ContDiff


