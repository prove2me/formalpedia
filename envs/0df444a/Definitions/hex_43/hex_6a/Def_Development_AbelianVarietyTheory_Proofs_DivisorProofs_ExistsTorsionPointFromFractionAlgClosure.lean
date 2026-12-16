-- Prove2me | Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionPointFromFractionAlgClosure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:19:21.60083+00:00
-- url     : https://prove2.me/theorems/436a89bb-7e7f-5dc1-aad4-174c39004192
-- title:
--   Exists Torsion Point From Fraction Alg Closure
-- statement:
--   Definitions and structural lemmas for Exists Torsion Point From Fraction Alg Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionPointFromFractionAlgClosure.lean

import Mathlib
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionRationalOverFiniteExt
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
noncomputable section
namespace GlobalTheory.Mum.UpExt
end GlobalTheory.Mum.UpExt


