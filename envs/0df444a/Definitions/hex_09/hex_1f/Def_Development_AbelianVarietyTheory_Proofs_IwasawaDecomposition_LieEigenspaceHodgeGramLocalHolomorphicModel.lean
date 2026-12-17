-- Prove2me | Definitions.hex_09.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceHodgeGramLocalHolomorphicModel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceHodgeGramLocalHolomorphicModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:01:59.21258+00:00
-- url     : https://prove2.me/theorems/091f1012-d9dc-50f6-bb04-16ee3103b1bf
-- title:
--   Lie Eigenspace Hodge Gram Local Holomorphic Model
-- statement:
--   Definitions and structural lemmas for Lie Eigenspace Hodge Gram Local Holomorphic Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LieEigenspaceHodgeGramLocalHolomorphicModel.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_36.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentEqOfSameModulusPoint
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHoloFrameChart
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHoloCoordFrameAt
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
open scoped ComplexOrder Topology
open GlobalTheory.PointFormSign Matrix
open ReciprocityTheory.L2DbarEstimates (V)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieBase.LocalModel
end GlobalTheory.LieBase.LocalModel


