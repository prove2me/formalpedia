-- Prove2me | solution 2 for NonAbelianSidonDichotomy.allUpTo_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:46:16.422132+00:00
-- url     : https://prove2.me/submissions/7ee0a5f9-3901-4150-b763-9b4cb63b5d33

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      allUpTo P k hk = true ↔ ∀ (i : Nat) (hi : i < k), P ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = true
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | k + 1, hk => by
    constructor
    · intro h i hi
      simp only [allUpTo, Bool.and_eq_true] at h
      by_cases hik : i = k
      · subst hik; exact h.2
      · exact (solution P k (Nat.le_of_succ_le hk)).mp h.1 i (by omega)
    · intro h
      simp only [allUpTo, Bool.and_eq_true]
      constructor
      · exact (solution P k (Nat.le_of_succ_le hk)).mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      · exact h k (Nat.lt_succ_self k)
