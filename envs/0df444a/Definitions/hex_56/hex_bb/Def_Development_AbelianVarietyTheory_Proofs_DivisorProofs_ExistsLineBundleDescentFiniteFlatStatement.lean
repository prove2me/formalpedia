-- Prove2me | Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentFiniteFlatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentFiniteFlatStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T13:56:09.718034+00:00
-- url     : https://prove2.me/theorems/56bb05f3-0444-5cce-a413-00f43ec51be0
-- title:
--   Exists Line Bundle Descent Finite Flat Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Descent Finite Flat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleDescentFiniteFlatStatement.lean

import Mathlib
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentFiniteFlat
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


