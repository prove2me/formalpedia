-- Prove2me | Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
-- name    : Scott1982_Factoid25
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:08:19.298227+00:00
-- url     : https://prove2.me/theorems/d2aabd86-6e2a-53cb-a494-c41119f676eb
-- title:
--   Factoid25
-- statement:
--   Definitions and structural lemmas for Factoid25, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid25.lean

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
set_option autoImplicit true
namespace Scott1982
namespace Factoid25
inductive Token : Type where
  | bot
  | interval (lo hi : ℕ) (hlt : lo < hi)
namespace Token
instance instDecidableEq : DecidableEq Token
  | bot, bot => isTrue rfl
  | bot, interval _ _ _ => isFalse Token.noConfusion
  | interval _ _ _, bot => isFalse Token.noConfusion
  | interval n m _, interval n' m' _ =>
    if h : n = n' ∧ m = m' then
      isTrue (by
        rcases h with ⟨rfl, rfl⟩
        rfl)
    else
      isFalse (by
        intro hEq
        injection hEq with hn hm
        exact h ⟨hn, hm⟩)
end Token
def Sat (x : ℚ) : Token → Prop
  | .bot => True
  | .interval lo hi _ => (lo : ℚ) < x ∧ x < (hi : ℚ)
theorem sat_midpoint {lo hi : ℕ} (hlt : lo < hi) :
    Sat (((lo : ℚ) + (hi : ℚ)) / 2) (.interval lo hi hlt) := by
  have h2 : (0 : ℚ) < 2 := by norm_num
  have _hlo : (lo : ℚ) < (hi : ℚ) := Nat.cast_lt.mpr hlt
  constructor
  · -- lo < (lo+hi)/2 ↔ 2*lo < lo+hi ↔ lo < hi
    rw [lt_div_iff₀ h2]
    linarith
  · rw [div_lt_iff₀ h2]
    linarith
theorem sat_sing (t : Token) : ∃ x : ℚ, Sat x t := by
  cases t with
  | bot => exact ⟨0, trivial⟩
  | interval lo hi hlt => exact ⟨_, sat_midpoint hlt⟩
def ofSatisfaction {τ : Type*} [DecidableEq τ] {Point : Type*}
    (Sat : Point → τ → Prop) (bot : τ)
    (sat_bot : ∀ p, Sat p bot)
    (sat_sing : ∀ t, ∃ p, Sat p t) : InfoSys τ where
  bot := bot
  Con := {u | ∃ p, ∀ t ∈ u, Sat p t}
  Ent u X := (∃ p, ∀ t ∈ u, Sat p t) ∧ ∀ p, (∀ t ∈ u, Sat p t) → Sat p X
  con_subset := by
    rintro u v ⟨p, hp⟩ hsub
    exact ⟨p, fun t ht => hp t (hsub ht)⟩
  con_sing := by
    intro a
    obtain ⟨p, hp⟩ := sat_sing a
    exact ⟨p, fun t ht => by
      rw [Finset.mem_singleton] at ht
      subst ht
      exact hp⟩
  ent_con := by
    rintro u a ⟨⟨p, hp⟩, hEnt⟩
    exact ⟨p, fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hEnt p hp
      · exact hp t ht'⟩
  ent_bot := by
    intro u hu
    exact ⟨hu, fun p _ => sat_bot p⟩
  ent_refl := by
    intro u a hu ha
    exact ⟨hu, fun p hp => hp a ha⟩
  ent_trans := by
    intro u v c hv _hu hvu ⟨_, huEnt⟩
    refine ⟨hv, fun p hp => huEnt p ?_⟩
    intro y hy
    exact (hvu y hy).2 p hp
example : InfoSys Token :=
  ofSatisfaction Sat Token.bot (fun _ => trivial) sat_sing
end Factoid25
end Scott1982


