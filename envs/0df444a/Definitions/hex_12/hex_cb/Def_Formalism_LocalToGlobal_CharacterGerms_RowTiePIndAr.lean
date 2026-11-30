-- Prove2me | Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:41:12.521856+00:00
-- url     : https://prove2.me/theorems/12cb0428-e3ff-5caf-90c5-790fb0daad3f
-- title:
--   Row Tie PInd Ar
-- statement:
--   Definitions and structural lemmas for Row Tie PInd Ar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
def Cg (V : VF C) (δ : ℝ) (x y : C) : Prop := V.Ge δ (x - y)
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
def TT (d : ℕ) [NeZero d] : Finset (ZMod d × ZMod d) := Finset.univ.filter fun t => t.1 ≠ t.2
def fac (V : VF C) (em : ZMod d → O →+* C) (xs : ZMod d × ZMod d → O) (a b : ZMod d) (s : ℕ) (t : ZMod d × ZMod d) : C :=
  -(∑ j ∈ Finset.range (V.l ^ d - 1), (em b (xs t) * (em a (xs t))⁻¹ ^ (V.l ^ s)) ^ j)
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
end Formalism.L2.FormalSeriesBounds


