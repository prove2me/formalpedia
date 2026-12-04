-- Prove2me | Definitions.hex_74.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:17:43.430593+00:00
-- url     : https://prove2.me/theorems/74ee2f46-2b03-516a-818d-2a2e82934a79
-- title:
--   Geometrically Integral
-- statement:
--   Definitions and structural lemmas for Geometrically Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeometricallyIntegral.lean

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
open scoped TensorProduct
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
end GlobalTheory.FlagBundle


