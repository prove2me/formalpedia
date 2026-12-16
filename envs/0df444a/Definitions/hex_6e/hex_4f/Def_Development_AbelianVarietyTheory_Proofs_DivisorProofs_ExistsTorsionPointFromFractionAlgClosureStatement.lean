-- Prove2me | Definitions.hex_6e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosureStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:47.684435+00:00
-- url     : https://prove2.me/theorems/6e4f5af7-ba8a-542c-accc-d5bd80a7a9a3
-- title:
--   Exists Torsion Point From Fraction Alg Closure Statement
-- statement:
--   Definitions and structural lemmas for Exists Torsion Point From Fraction Alg Closure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionPointFromFractionAlgClosureStatement.lean

import Mathlib
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosure
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionSecPull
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
open GlobalTheory.Mum GlobalTheory.Mum.UpExt GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR


