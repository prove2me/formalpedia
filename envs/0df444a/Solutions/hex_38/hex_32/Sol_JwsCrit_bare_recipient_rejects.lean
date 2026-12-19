-- Prove2me | solution 1 for JwsCrit.bare_recipient_rejects
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:38:06.202561+00:00
-- url     : https://prove2.me/submissions/579c7cd4-2c6b-4f2c-a2f4-f58f059720f4

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_bare_recipient_rejects (h : Header) (hwf : wellFormed h) (hc : "crit" ∈ h.names) :
    ¬ processable [] h := by
  intro hp
  obtain ⟨hne, -, -⟩ := hwf.2 hc
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
  exact absurd (hp hc n hn) (by simp)

end JwsCrit

open JwsCrit

theorem solution (h : Header) (hwf : wellFormed h) (hc : "crit" ∈ h.names) :
    ¬ processable [] h :=
  JwsCrit.aux_main_bare_recipient_rejects h hwf hc
