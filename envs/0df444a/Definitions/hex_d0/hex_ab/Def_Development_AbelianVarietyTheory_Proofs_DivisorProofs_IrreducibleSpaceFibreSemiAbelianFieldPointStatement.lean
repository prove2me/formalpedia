-- Prove2me | Definitions.hex_d0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:08:59.275951+00:00
-- url     : https://prove2.me/theorems/d0abf727-3ec3-598f-84af-aadf3e53ed2a
-- title:
--   Irreducible Space Fibre Semi Abelian Field Point Statement
-- statement:
--   Definitions and structural lemmas for Irreducible Space Fibre Semi Abelian Field Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleSpaceFibreSemiAbelianFieldPointStatement.lean

import Mathlib
import Definitions.hex_d1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleSpaceFibreSemiAbelianFieldPoint
import Definitions.hex_79.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFarSet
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


