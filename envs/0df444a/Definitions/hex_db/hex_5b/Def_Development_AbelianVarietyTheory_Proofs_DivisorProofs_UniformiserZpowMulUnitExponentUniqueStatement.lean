-- Prove2me | Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:47:58.860485+00:00
-- url     : https://prove2.me/theorems/db5b6f26-e1f7-5c55-b81a-add3cbf3fca3
-- title:
--   Uniformiser Zpow Mul Unit Exponent Unique Statement
-- statement:
--   Definitions and structural lemmas for Uniformiser Zpow Mul Unit Exponent Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformiserZpowMulUnitExponentUniqueStatement.lean

import Mathlib
import Definitions.hex_8f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUnique
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


