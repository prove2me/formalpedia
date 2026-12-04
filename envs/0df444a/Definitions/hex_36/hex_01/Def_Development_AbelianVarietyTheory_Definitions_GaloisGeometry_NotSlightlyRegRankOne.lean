-- Prove2me | Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotSlightlyRegRankOne
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotSlightlyRegRankOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:49:04.907583+00:00
-- url     : https://prove2.me/theorems/36014540-37bb-5d52-b5c7-95f1e971f112
-- title:
--   Not Slightly Reg Rank One
-- statement:
--   Definitions and structural lemmas for Not Slightly Reg Rank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotSlightlyRegRankOne.lean

import Mathlib
import Definitions.hex_eb.hex_18.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OddOrSlightlyRegIffOfEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
open GlobalTheory.CBGal
namespace GlobalTheory.CBGal.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CBGal.Model
end


