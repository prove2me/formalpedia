-- Prove2me | solution 1 for Nock.Verb.enum_den_F
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:26:44.580433+00:00
-- url     : https://prove2.me/submissions/ff7e8ae4-9cd9-445f-9b8d-1afdbe1a5fba

module
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_e2.hex_1a.Def_LeanPool_PureNock_PureCompleteHint
public import Theorems.hex_96.hex_09.Thm_Nock_Verb_den_children_F
public import Theorems.hex_f4.hex_de.Thm_Nock_Verb_editOk_children


set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
namespace Nock.Verb
theorem _root_.solution {F : Nat} : ∀ (v : Verb), editOk v = true → ∀ (c : Nat) (x : Noun),
    den F v = some x → ∀ p ∈ (enum v c).2, ∃ y, den F p.2 = some y := by
  intro v
  induction v with
  | leaf k => intro _ c x _ p hp; simp [enum] at hp
  | node a l r ihl ihr =>
      intro hok c x hd p hp
      obtain ⟨hokl, hokr⟩ := editOk_children hok
      obtain ⟨⟨yl, hyl⟩, ⟨yr, hyr⟩⟩ := den_children_F hok hd
      simp only [enum, List.mem_cons, List.mem_append] at hp
      rcases hp with hroot | hleft | hright
      · subst hroot; exact ⟨x, hd⟩
      · exact ihl hokl (c + 1) yl hyl p hleft
      · exact ihr hokr _ yr hyr p hright
end Nock.Verb
