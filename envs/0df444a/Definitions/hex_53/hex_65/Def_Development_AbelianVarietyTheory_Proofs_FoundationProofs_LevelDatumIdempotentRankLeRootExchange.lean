-- Prove2me | Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:19:33.332813+00:00
-- url     : https://prove2.me/theorems/53655c26-081c-4b60-9981-4d5500651c04
-- title:
--   Level Datum Idempotent Rank Le Root Exchange
-- statement:
--   Definitions and structural lemmas for Level Datum Idempotent Rank Le Root Exchange, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankLeRootExchange.lean

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
namespace GlobalTheory.BadShare.RxStep
def sgOf {G : Type} [Group G] [Finite G] (S : G → Prop) (h1 : S 1) (hm : ∀ u v, S u → S v → S (u * v)) :
    Subgroup G where
  carrier := {u | S u}
  one_mem' := h1
  mul_mem' := fun {a b} ha hb => hm a b ha hb
  inv_mem' := fun {a} ha => by
    have hp : ∀ n : ℕ, S (a ^ n) := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ]; exact hm _ _ ih ha
    have ho : 0 < orderOf a := orderOf_pos a
    have : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel ho, pow_orderOf_eq_one]
    show S a⁻¹
    rw [this]; exact hp _
def tv {F : Type} [Field F] {N : ℕ} (e f : Fin N → F) (h : f ⬝ᵥ e = 0) : GL (Fin N) F :=
  ⟨1 + Matrix.vecMulVec e f, 1 - Matrix.vecMulVec e f,
    by simp [add_mul, mul_sub, Matrix.vecMulVec_mul_vecMulVec, h],
    by simp [sub_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec, h]⟩
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
def rowGrp (i : Fin N) (W : Fin N → Prop) (hi : ¬ W i) : Subgroup (GG g N) :=
  sgOf (fun u => ∃ ξ : Fin N → ZMod g, (∀ a, ¬ W a → ξ a = 0) ∧ u.val = 1 + Matrix.vecMulVec (Pi.single i 1) ξ)
    ⟨0, fun _ _ => rfl, by simp⟩ (by
      rintro u v ⟨ξ, h, hu⟩ ⟨ξ', h', hv⟩
      refine ⟨ξ + ξ', fun a ha => by simp [h a ha, h' a ha], ?_⟩
      rw [Units.val_mul, hu, hv]
      simp [add_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec, h i hi, Matrix.vecMulVec_add, add_assoc])
def colGrp (j : Fin N) (W : Fin N → Prop) (hj : ¬ W j) : Subgroup (GG g N) :=
  sgOf (fun u => ∃ η : Fin N → ZMod g, (∀ a, ¬ W a → η a = 0) ∧ u.val = 1 + Matrix.vecMulVec η (Pi.single j 1))
    ⟨0, fun _ _ => rfl, by simp⟩ (by
      rintro u v ⟨ξ, h, hu⟩ ⟨ξ', h', hv⟩
      refine ⟨ξ + ξ', fun a ha => by simp [h a ha, h' a ha], ?_⟩
      rw [Units.val_mul, hu, hv]
      simp [add_mul, mul_add, Matrix.vecMulVec_mul_vecMulVec, h' j hj, Matrix.add_vecMulVec, add_assoc])
end GlobalTheory.BadShare.RxStep


