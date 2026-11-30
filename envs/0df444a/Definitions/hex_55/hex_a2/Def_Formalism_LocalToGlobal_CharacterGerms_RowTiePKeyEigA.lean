-- Prove2me | Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:24:51.276885+00:00
-- url     : https://prove2.me/theorems/55a26d0f-ab3d-5d86-8d86-474f8047798c
-- title:
--   Row Tie PKey Eig A
-- statement:
--   Definitions and structural lemmas for Row Tie PKey Eig A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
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
namespace RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj
section Lim
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
def MT (V : VF C) (A : ℕ → Matrix (Fin n) (Fin n) C) (B : Matrix (Fin n) (Fin n) C) : Prop :=
  ∀ i j, Tends V (fun k => A k i j) (B i j)
def IntM (V : VF C) (A : Matrix (Fin n) (Fin n) C) : Prop := ∀ i j, V.Ge 0 (A i j)
variable {A A' : ℕ → Matrix (Fin n) (Fin n) C} {B B' : Matrix (Fin n) (Fin n) C}
end Lim
section Key
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)
def Acl : Set (Matrix (Fin n) (Fin n) C) := {B | ∃ s : ℕ → O, MT V (fun k => K.P * K.ρ (s k)) B}
end Key
end RowTiePKeyEig
end Formalism.L2.FormalSeriesBounds


