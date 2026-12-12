-- Prove2me | Definitions.hex_98.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProperStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProperStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:28.282986+00:00
-- url     : https://prove2.me/theorems/988a031e-b30d-5654-b58d-a28d494d066e
-- title:
--   Abelian Of Field Extension Pullback Proper Statement
-- statement:
--   Definitions and structural lemmas for Abelian Of Field Extension Pullback Proper Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianOfFieldExtensionPullbackProperStatement.lean

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianOfFieldExtensionPullbackProper
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc


