-- Prove2me | solution 1 for PvsNP.product_replay_patterns_le_accepted
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T22:43:23.359495+00:00
-- url     : https://prove2.me/submissions/6f1f6c6b-0a22-42f2-93dd-8dd201b10e38

import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

theorem solution {Region Position Symbol : Type*} [Fintype Region]
    (owner : Position → Region)
    (patterns : (r : Region) → Finset ({i : Position // owner i = r} → Symbol))
    (accepted : Finset (Position → Symbol))
    (replays : ∀ profile : (r : Region) → ↥(patterns r),
      (fun i => (profile (owner i)).val ⟨i, rfl⟩) ∈ accepted) :
    (∏ r : Region, (patterns r).card) ≤ accepted.card := by
  classical
  let assemble (profile : (r : Region) → ↥(patterns r)) : ↥accepted :=
    ⟨fun i => (profile (owner i)).val ⟨i, rfl⟩, replays profile⟩
  have unique : Function.Injective assemble := by
    intro a b same
    funext r
    apply Subtype.ext
    funext i
    obtain ⟨i, owned⟩ := i
    subst r
    exact congrFun (congrArg Subtype.val same) i
  calc
    _ = Fintype.card ((r : Region) → ↥(patterns r)) := by rw [Fintype.card_pi]; simp
    _ ≤ Fintype.card (↥accepted) := Fintype.card_le_of_injective assemble unique
    _ = _ := Fintype.card_coe accepted
