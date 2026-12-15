-- Prove2me | solution 1 for LangtonsAnt.exists_min
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:59.121013+00:00
-- url     : https://prove2.me/submissions/6a7cb39a-a989-4fee-a629-e5860e7d85cf

import Definitions.hex_6f.hex_38.Def_LangtonsAnt_Reduce

open LangtonsAnt in
theorem solution (p : Nat → Prop) (h : ∃ t, p t) : ∃ t, p t ∧ ∀ t', t' < t → ¬ p t' := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases hm : ∃ t', t' < t ∧ p t'
    · obtain ⟨t', hlt, hp⟩ := hm
      exact ih t' hlt hp
    · exact ⟨t, ht, fun t' hlt hp => hm ⟨t', hlt, hp⟩⟩
