-- Prove2me | solution 1 for LangtonsAnt.allBelow_spec
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:30.690022+00:00
-- url     : https://prove2.me/submissions/25ecbce7-cd72-4943-b67c-95c33648a89a

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast

open LangtonsAnt in
theorem solution {f : Nat → Bool} : ∀ {n : Nat}, allBelow f n = true → ∀ i, i < n → f i = true
| 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    unfold allBelow at h
    rw [Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]
      exact h.1
    · exact solution h.2 i (by omega)
