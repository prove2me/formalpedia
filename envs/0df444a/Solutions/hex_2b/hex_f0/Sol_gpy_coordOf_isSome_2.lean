-- Prove2me | solution 2 for gpy_coordOf_isSome
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:19:16.580126+00:00
-- url     : https://prove2.me/submissions/5d03f0e0-3123-4f84-b279-aad8ce3f0f86

import Mathlib
open Classical
theorem solution {k : ℕ} {d : Fin k → ℕ} {p : ℕ} :
    ((if hex : ∃ j', p ∣ d j' then some (Classical.choose hex) else none)).isSome ↔
      ∃ j, p ∣ d j  := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
