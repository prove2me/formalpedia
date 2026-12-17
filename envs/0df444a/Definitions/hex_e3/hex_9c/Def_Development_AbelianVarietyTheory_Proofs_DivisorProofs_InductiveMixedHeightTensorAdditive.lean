-- Prove2me | Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightTensorAdditive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightTensorAdditive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:09.117969+00:00
-- url     : https://prove2.me/theorems/e39c0687-176e-511f-9765-d2b977f0bd7c
-- title:
--   Inductive Mixed Height Tensor Additive
-- statement:
--   Definitions and structural lemmas for Inductive Mixed Height Tensor Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InductiveMixedHeightTensorAdditive.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_64.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArithStatement
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchIntegralAdditiveAndDiagonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.MixHt
end GlobalTheory.MixHt


