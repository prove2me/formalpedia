-- Prove2me | Definitions.hex_4c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntersectionEqLineBundleIntersectiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntersectionEqLineBundleIntersectiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:36:00.917474+00:00
-- url     : https://prove2.me/theorems/4ce1879c-f28e-5999-8cd5-5bedfddcb51b
-- title:
--   Abelian Variety Intersection Eq Line Bundle Intersecti Statement
-- statement:
--   Definitions and structural lemmas for Abelian Variety Intersection Eq Line Bundle Intersecti Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyIntersectionEqLineBundleIntersectiStatement.lean

import Mathlib
import Definitions.hex_9e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntersectionEqLineBundleIntersecti
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


