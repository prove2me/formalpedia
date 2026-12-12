-- Prove2me | Definitions.hex_d1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianGenericEndomorphismExtendsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianGenericEndomorphismExtendsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:37:02.608367+00:00
-- url     : https://prove2.me/theorems/d1a84017-cd53-5a55-81d5-5b598e45b5c7
-- title:
--   Semi Abelian Generic Endomorphism Extends Statement
-- statement:
--   Definitions and structural lemmas for Semi Abelian Generic Endomorphism Extends Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianGenericEndomorphismExtendsStatement.lean

import Mathlib
import Definitions.hex_81.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianGenericEndomorphismExtends
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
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


