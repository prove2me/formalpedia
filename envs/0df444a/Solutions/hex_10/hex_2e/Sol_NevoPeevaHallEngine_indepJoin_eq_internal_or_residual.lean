-- Prove2me | solution 1 for NevoPeevaHallEngine.indepJoin_eq_internal_or_residual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:58:19.373185+00:00
-- url     : https://prove2.me/submissions/629f18cb-0bc0-413c-bc13-f069bb7f772b

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
open NevoPeevaHallEngine
theorem neighbor_iff {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = true ↔ ∃ u, X u = true ∧ G.adj u v = true := by
  unfold neighbor
  have : ∀ (m : Nat) (p : Fin m → Bool), anyFin m p = true ↔ ∃ i, p i = true := by
    intro m
    induction m with
    | zero => intro p; simp [anyFin]
    | succ k ih =>
      intro p
      simp only [anyFin, Bool.or_eq_true]
      rw [ih]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨⟨k, Nat.lt_succ_self k⟩, h⟩
        · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val = k
        · left; have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
          rw [← this]; exact hi
        · right; exact ⟨⟨i.val, by omega⟩, hi⟩
  rw [this]; simp

theorem solution {n : Nat} (G : SimpleGraph n)
    (z W : Fin n → Bool) (hW : IsIndep G W) (v : Fin n) :
    indepJoin G z W v = (internalComplement G z W v || residualPart G z W v) := by
  have key : W v = true → neighbor G W v = false := by
    intro hv
    cases h : neighbor G W v with
    | false => rfl
    | true =>
      obtain ⟨u, hu, hadj⟩ := (neighbor_iff G W v).1 h
      rw [hW u v hu hv] at hadj; exact absurd hadj (by simp)
  unfold indepJoin internalComplement residualPart
  cases hz : z v <;> cases hw : W v <;> cases hnW : neighbor G W v <;> cases hnz : neighbor G z v <;> simp
  all_goals (have := key hw; rw [hnW] at this; simp at this)
