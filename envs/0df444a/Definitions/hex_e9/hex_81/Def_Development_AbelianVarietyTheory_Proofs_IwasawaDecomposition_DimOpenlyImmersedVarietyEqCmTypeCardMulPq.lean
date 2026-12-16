-- Prove2me | Definitions.hex_e9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimOpenlyImmersedVarietyEqCmTypeCardMulPq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimOpenlyImmersedVarietyEqCmTypeCardMulPq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:20:25.44848+00:00
-- url     : https://prove2.me/theorems/e9815025-3909-5f56-8001-8238b7eb4c7a
-- title:
--   Dim Openly Immersed Variety Eq Cm Type Card Mul Pq
-- statement:
--   Definitions and structural lemmas for Dim Openly Immersed Variety Eq Cm Type Card Mul Pq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DimOpenlyImmersedVarietyEqCmTypeCardMulPq.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open scoped ComplexOrder Topology
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.ChartRestriction.G.FD (Frame mat)
namespace GlobalTheory.OpenBaseDim
end GlobalTheory.OpenBaseDim


