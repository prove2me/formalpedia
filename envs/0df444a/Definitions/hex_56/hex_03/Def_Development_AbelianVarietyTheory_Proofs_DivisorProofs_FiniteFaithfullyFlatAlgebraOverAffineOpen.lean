-- Prove2me | Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFaithfullyFlatAlgebraOverAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFaithfullyFlatAlgebraOverAffineOpen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T05:06:31.421733+00:00
-- url     : https://prove2.me/theorems/560353fb-da6f-56f9-98f3-83139ca69171
-- title:
--   Finite Faithfully Flat Algebra Over Affine Open
-- statement:
--   Definitions and structural lemmas for Finite Faithfully Flat Algebra Over Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFaithfullyFlatAlgebraOverAffineOpen.lean

import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
open TensorProduct
namespace GlobalTheory
end GlobalTheory


