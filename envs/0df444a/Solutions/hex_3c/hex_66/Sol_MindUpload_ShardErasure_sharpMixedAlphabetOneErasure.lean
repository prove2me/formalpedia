-- Prove2me | solution 1 for MindUpload.ShardErasure.sharpMixedAlphabetOneErasure
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:16:22.501495+00:00
-- url     : https://prove2.me/submissions/e0da53bc-b9ae-4251-8272-0479114c455a

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

theorem solution (q m Q : ℕ) (a : Fin q → ℕ)
    (hQ : 0 < Q) (ha : ∀ i, a i ≤ Q) :
    (∃ code : Fin m → Fin (q + 1) → ℕ,
      (∀ x, code x 0 < Q) ∧
      (∀ x i, code x i.succ < a i) ∧
      (∀ (j : Fin (q + 1)) (x y : Fin m),
        (∀ k, k ≠ j → code x k = code y k) → x = y)) ↔
      m ≤ ∏ i, a i := by
  constructor
  · rintro ⟨code, h0, hs, hj⟩
    let F : Fin m → ((i : Fin q) → Fin (a i)) := fun x i => ⟨code x i.succ, hs x i⟩
    have hF : Function.Injective F := by
      intro x y hxy
      apply hj 0 x y
      intro k hk
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hk
      have := congrFun hxy i
      simpa [F] using congrArg Fin.val this
    have := Fintype.card_le_of_injective F hF
    simpa [Fintype.card_pi] using this
  · intro hm
    have hc : Fintype.card (Fin m) ≤ Fintype.card ((i : Fin q) → Fin (a i)) := by
      simpa [Fintype.card_pi] using hm
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let code : Fin m → Fin (q + 1) → ℕ := fun x =>
      Fin.cases ((∑ i, (e x i : ℕ)) % Q) (fun i => (e x i : ℕ))
    refine ⟨code, fun x => Nat.mod_lt _ hQ, fun x i => (e x i).2, ?_⟩
    intro j x y hxy
    have key : ∀ i, i.succ ≠ j → (e x i : ℕ) = e y i := fun i hi => hxy i.succ hi
    apply e.injective
    funext i
    apply Fin.ext
    by_cases hij : i.succ = j
    · subst hij
      have h0 : (∑ k, (e x k : ℕ)) % Q = (∑ k, (e y k : ℕ)) % Q := hxy 0 (Fin.succ_ne_zero i).symm
      have hrest : ∑ k ∈ Finset.univ.erase i, (e x k : ℕ) = ∑ k ∈ Finset.univ.erase i, (e y k : ℕ) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply key
        intro h
        exact (Finset.mem_erase.1 hk).1 (Fin.succ_injective _ h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrest] at h0
      have h1 : (e x i : ℕ) % Q = (e y i : ℕ) % Q := Nat.ModEq.add_right_cancel' _ h0
      rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (e x i).2 (ha i)),
        Nat.mod_eq_of_lt (lt_of_lt_of_le (e y i).2 (ha i))] at h1
    · exact key i hij
