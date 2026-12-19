-- Prove2me | solution 1 for ChoresWMMS.RatInstance.allocationCode_length_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:14:59.129844+00:00
-- url     : https://prove2.me/submissions/aaa79654-2a65-449a-bbb6-c407f2c9632b

import Theorems.hex_4f.hex_44.Thm_ChoresWMMS_enc_length_bounds

open ChoresWMMS ChoresWMMS.RatInstance

namespace ACL

theorem flatMap_len_le {α : Type} (f : α → List Bool) (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).length ≤ c) → (l.flatMap f).length ≤ l.length * c := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x r ih =>
    intro h
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    nlinarith

theorem flatMap_len_ge {α : Type} (f : α → List Bool) (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, c ≤ (f x).length) → l.length * c ≤ (l.flatMap f).length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x r ih =>
    intro h
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    nlinarith

end ACL

open ACL

theorem solution (I : RatInstance) (A : Fin I.m → Fin (I.nPred + 1)) :
    (allocationCode A).length ≤ I.m * (2 * (I.nPred + 1) + 1) ∧
    3 * ((I.nPred + 1) * I.m) ≤ I.code.length ∧
    (allocationCode A).length ≤ I.code.length := by
  obtain ⟨hN, hR, -⟩ := enc_length_bounds
  have hsize : ∀ e : Fin I.m, Nat.size (A e : ℕ) ≤ I.nPred + 1 := by
    intro e
    rw [Nat.size_le]
    exact lt_of_lt_of_le (A e).isLt (le_of_lt (Nat.lt_two_pow_self))
  have h1 : (allocationCode A).length ≤ I.m * (2 * (I.nPred + 1) + 1) := by
    unfold allocationCode
    have := flatMap_len_le (fun e : Fin I.m => encNat (A e).val) (2 * (I.nPred + 1) + 1)
      (List.finRange I.m) (fun e _ => by rw [hN]; have := hsize e; omega)
    simpa using this
  have hR3 : ∀ q : ℚ, 3 ≤ (encRat q).length := fun q => by rw [hR]; omega
  have h2 : 3 * ((I.nPred + 1) * I.m) ≤ I.code.length := by
    unfold code
    have hrow : ∀ i : Fin (I.nPred + 1), I.m * 3 ≤
        ((List.finRange I.m).flatMap fun e => encRat (I.v i e)).length := by
      intro i
      have := flatMap_len_ge (fun e : Fin I.m => encRat (I.v i e)) 3 (List.finRange I.m)
        (fun e _ => hR3 _)
      simpa using this
    have := flatMap_len_ge (fun i : Fin (I.nPred + 1) =>
      (List.finRange I.m).flatMap fun e => encRat (I.v i e)) (I.m * 3)
      (List.finRange (I.nPred + 1)) (fun i _ => hrow i)
    simp only [List.length_finRange] at this
    simp only [List.length_append]
    nlinarith
  refine ⟨h1, h2, le_trans h1 ?_⟩
  refine le_trans ?_ h2
  nlinarith
