-- Prove2me | Definitions.hex_e8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIrreducibleCompOfIsOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricallyIrreducibleCompOfIsOpenImmersion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:10:36.674197+00:00
-- url     : https://prove2.me/theorems/e816681a-d9ab-5e2d-ba8f-fde5d24e63c1
-- title:
--   Geometrically Irreducible Comp Of Is Open Immersion
-- statement:
--   Definitions and structural lemmas for Geometrically Irreducible Comp Of Is Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricallyIrreducibleCompOfIsOpenImmersion.lean

import Definitions.hex_4b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairUOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option autoImplicit false
namespace GlobalTheory.OpenGeomIrr
end GlobalTheory.OpenGeomIrr


