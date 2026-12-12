-- Prove2me | solution 1 for NonAbelianSidonDichotomy.allFin_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:46:07.528367+00:00
-- url     : https://prove2.me/submissions/f3716700-1ed0-403d-8f4f-d8fbde46e5ea

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {n : Nat} (P : Fin n → Bool) :
    allFin P = true ↔ ∀ x : Fin n, P x = true := by
  have key : ∀ (k : Nat) (hk : k ≤ n),
      allUpTo P k hk = true ↔ ∀ (i : Nat) (hi : i < k), P ⟨i, Nat.lt_of_lt_of_le hi hk⟩ = true := by
    intro k
    induction k with
    | zero => intro hk; simp [allUpTo]
    | succ k ih =>
      intro hk
      simp only [allUpTo, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · subst h; exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩
  unfold allFin
  rw [key]
  constructor
  · intro h x; exact h x.1 x.2
  · intro h i hi; exact h ⟨i, hi⟩
