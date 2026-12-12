-- Prove2me | Definitions.hex_b5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointOfPointOverFieldExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointOfPointOverFieldExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:14.3179+00:00
-- url     : https://prove2.me/theorems/b5f42efc-0490-5907-9c39-a65955f9374f
-- title:
--   Exists Rational Point Of Point Over Field Extension Statement
-- statement:
--   Definitions and structural lemmas for Exists Rational Point Of Point Over Field Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalPointOfPointOverFieldExtensionStatement.lean

import Mathlib
import Definitions.hex_c6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointOfPointOverFieldExtension
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


