-- Prove2me | Definitions.hex_ae.hex_b5.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAdm
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTieAdm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T00:08:50.31684+00:00
-- url     : https://prove2.me/theorems/aeb5a15f-ac54-409d-b792-d029586ea4b3
-- title:
--   Row Tie Adm
-- statement:
--   Definitions and structural lemmas for Row Tie Adm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieAdm.lean

import Definitions.hex_c7.hex_2b.Def_Formalism_LocalToGlobal_CharacterGerms_BlockMembershipSelfConjugate
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
namespace Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds
section Jet
variable {C : Type} [Field C] {σ : Type}
end Jet
section Par
end Par
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
  (X : RowData C V d I J) (F : Flag X)
end Formalism.L2.FormalSeriesBounds.RF
namespace Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds
section G
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I J : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)] [∀ o g, Fintype (J o g)]
  (X : ∀ o, RowData C V d (I o) (J o)) (F : ∀ o, Flag (X o)) (Z : Finset Orb) (ga : Orb → Fin 2 → ZMod d → ℕ → ℕ)
end G
section Cc
variable {C : Type} [Field C] {V : VF C}
  {Orb : Type} [Fintype Orb] {I J : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)] [∀ o g, Fintype (J o g)]
  (X : ∀ o, RowData C V 2 (I o) (J o)) (F : ∀ o, Flag (X o)) (gaC : Orb → ZMod 2 → ℕ → ℕ)
end Cc
end Formalism.L2.FormalSeriesBounds.RF


