-- Prove2me | solution 2 for SLkWildCore.tame_set_shift2_disjoint_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:24:44.136038+00:00
-- url     : https://prove2.me/submissions/750c58a1-22fd-43af-a142-2ed5ebc6b0b9

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (k r : Nat) (hk : k ≥ 3) :
    let P := 2 * k + 1
    let d := r % P
    let inT (x : Nat) : Prop := x = k - 1 ∨ x = 2 * k - 1 ∨ x = 2 * k
    ¬ (inT d ∧ inT ((d + P - 2) % P)) := by
  intro P d inT ⟨h1, h2⟩
  have hshift : ∀ x : Nat, x < P → x ≥ 2 → (x + P - 2) % P = x - 2 := by
    intro x hx hx2
    have hEq : x + P - 2 = (x - 2) + P := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [inT] at h1 h2
  rcases h1 with hd1 | hd2 | hd3
  · rw [hd1, hshift (k - 1) (by omega) (by omega)] at h2; omega
  · rw [hd2, hshift (2 * k - 1) (by omega) (by omega)] at h2; omega
  · rw [hd3, hshift (2 * k) (by omega) (by omega)] at h2; omega
