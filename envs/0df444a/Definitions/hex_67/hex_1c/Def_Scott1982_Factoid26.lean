-- Prove2me | Definitions.hex_67.hex_1c.Def_Scott1982_Factoid26
-- name    : Scott1982_Factoid26
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:08:23.445983+00:00
-- url     : https://prove2.me/theorems/671cdfb6-915e-5e01-93d7-4de6870b84eb
-- title:
--   Factoid26
-- statement:
--   Definitions and structural lemmas for Factoid26, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid26.lean

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
set_option autoImplicit true
namespace Scott1982
namespace Factoid26
inductive Token (A B : Type*) where
  | bot
  | pair (a : A) (b : B)
  deriving DecidableEq
def Consistent {A B : Type*} (u : Finset (Token A B)) : Prop :=
  ∀ ⦃a : A⦄ ⦃b b' : B⦄,
    Token.pair a b ∈ u → Token.pair a b' ∈ u → b = b'
theorem consistent_singleton {A B : Type*} [DecidableEq A] [DecidableEq B]
    (t : Token A B) : Consistent ({t} : Finset (Token A B)) := by
  intro a b b' hb hb'
  rw [Finset.mem_singleton] at hb hb'
  -- both equal `t`; cases on `t`
  cases t with
  | bot =>
    cases hb
  | pair a0 b0 =>
    cases hb
    cases hb'
    rfl
theorem consistent_subset {A B : Type*} {u v : Finset (Token A B)} (huv : v ⊆ u)
    (hu : Consistent u) : Consistent v :=
  fun _a _b _b' hb hb' => hu (huv hb) (huv hb')
theorem consistent_insert_bot {A B : Type*} [DecidableEq A] [DecidableEq B]
    {u : Finset (Token A B)} (hu : Consistent u) :
    Consistent (insert (Token.bot : Token A B) u) := by
  intro a b b' hb hb'
  have hb1 : Token.pair a b ∈ u := by
    rcases Finset.mem_insert.mp hb with h | h
    · cases h
    · exact h
  have hb2 : Token.pair a b' ∈ u := by
    rcases Finset.mem_insert.mp hb' with h | h
    · cases h
    · exact h
  exact hu hb1 hb2
theorem consistent_insert_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    {u : Finset (Token A B)} {t : Token A B}
    (ht : t ∈ u) (hu : Consistent u) : Consistent (insert t u) := by
  simpa [Finset.insert_eq_of_mem ht] using hu
def Ent {A B : Type*} (u : Finset (Token A B)) (X : Token A B) : Prop :=
  Consistent u ∧ (X = Token.bot ∨ X ∈ u)
def partialFunctionSystem (A B : Type*) [DecidableEq A] [DecidableEq B] :
    InfoSys (Token A B) where
  bot := Token.bot
  Con := {u | Consistent u}
  Ent := Ent
  con_subset := by
    intro u v hu hv
    exact consistent_subset hv hu
  con_sing := fun t => consistent_singleton t
  ent_con := by
    rintro u a ⟨hu, hX⟩
    rcases hX with rfl | hmem
    · exact consistent_insert_bot hu
    · exact consistent_insert_mem hmem hu
  ent_bot := by
    intro u hu
    exact ⟨hu, Or.inl rfl⟩
  ent_refl := by
    intro u a hu ha
    exact ⟨hu, Or.inr ha⟩
  ent_trans := by
    intro u v c hv _hu hvu ⟨_, hc⟩
    refine ⟨hv, ?_⟩
    rcases hc with rfl | hc
    · exact Or.inl rfl
    · have ⟨_, hcv⟩ := hvu c hc
      exact hcv
example : InfoSys (Token ℕ Bool) := partialFunctionSystem ℕ Bool
end Factoid26
end Scott1982


