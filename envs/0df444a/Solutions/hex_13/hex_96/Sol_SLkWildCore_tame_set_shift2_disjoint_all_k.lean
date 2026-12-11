-- Prove2me | solution 1 for SLkWildCore.tame_set_shift2_disjoint_all_k
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:21:49.801293+00:00
-- url     : https://prove2.me/submissions/b7f6c657-0017-4b75-9436-a1aeb056335d

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution (k r : Nat) (hk : k ≥ 3) :
    let P := 2 * k + 1
    let d := r % P
    let inT (x : Nat) : Prop := x = k - 1 ∨ x = 2 * k - 1 ∨ x = 2 * k
    ¬ (inT d ∧ inT ((d + P - 2) % P)) := by
  dsimp only
  generalize r % (2 * k + 1) = d
  intro h
  obtain ⟨h1, h2⟩ := h
  have hd : 2 ≤ d ∧ d ≤ 2 * k := by rcases h1 with h | h | h <;> omega
  have e : (d + (2 * k + 1) - 2) % (2 * k + 1) = d - 2 := by
    rw [show d + (2 * k + 1) - 2 = (d - 2) + (2 * k + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [e] at h2
  rcases h1 with h | h | h <;> rcases h2 with h' | h' | h' <;> omega
