-- Prove2me | Definitions.hex_0d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsFibreOverPointIffFactorsProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsFibreOverPointIffFactorsProduct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:24:51.549181+00:00
-- url     : https://prove2.me/theorems/0deeee19-a8f7-5dbb-b382-e2d2a239b8bc
-- title:
--   Factors Fibre Over Point Iff Factors Product
-- statement:
--   Definitions and structural lemmas for Factors Fibre Over Point Iff Factors Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorsFibreOverPointIffFactorsProduct.lean

import Mathlib
import Definitions.hex_26.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TwistFlat
end GlobalTheory.TwistFlat


