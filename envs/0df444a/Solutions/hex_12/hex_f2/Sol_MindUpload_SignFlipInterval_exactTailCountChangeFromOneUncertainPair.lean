-- Prove2me | solution 1 for MindUpload.SignFlipInterval.exactTailCountChangeFromOneUncertainPair
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:14:23.044321+00:00
-- url     : https://prove2.me/submissions/fe68a5e1-e7a9-49bf-88e1-75e53ffa62eb

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

theorem solution {n : ℕ} (score : Fin n → ℤ)
    (A L U : ℤ) (hLU : L ≤ U) :
    let count := fun t : ℤ =>
      (Finset.univ.filter (fun i => A+t ≤ score i+t)).card +
      (Finset.univ.filter (fun i => A+t ≤ score i-t)).card
    let crossing :=
      (Finset.univ.filter (fun i => A+2*L ≤ score i ∧ score i < A+2*U)).card
    (∀ t, L ≤ t → t ≤ U → count U ≤ count t ∧ count t ≤ count L) ∧
    count L = count U + crossing := by
  intro count crossing
  have key : ∀ t, count t = (Finset.univ.filter (fun i => A ≤ score i)).card +
      (Finset.univ.filter (fun i => A + 2*t ≤ score i)).card := by
    intro t
    show (Finset.univ.filter (fun i => A+t ≤ score i+t)).card +
      (Finset.univ.filter (fun i => A+t ≤ score i-t)).card = _
    congr 1
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have mono : ∀ a b : ℤ, a ≤ b → (Finset.univ.filter (fun i => A + 2*b ≤ score i)).card ≤
      (Finset.univ.filter (fun i => A + 2*a ≤ score i)).card := by
    intro a b hab
    apply Finset.card_le_card
    intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  refine ⟨fun t h1 h2 => ?_, ?_⟩
  · rw [key, key, key]
    exact ⟨Nat.add_le_add_left (mono _ _ h2) _, Nat.add_le_add_left (mono _ _ h1) _⟩
  · rw [key, key, Nat.add_assoc]
    congr 1
    show _ = _ + (Finset.univ.filter (fun i => A+2*L ≤ score i ∧ score i < A+2*U)).card
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i => A + 2*L ≤ score i))
      (fun i => A + 2*U ≤ score i)]
    simp only [Finset.filter_filter]
    congr 1
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega


