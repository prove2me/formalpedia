-- Prove2me | solution 1 for Mata2024.Bridges.segmentCashRecursionCongruence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:41:29.258416+00:00
-- url     : https://prove2.me/submissions/0e60cf19-21df-4f53-b407-4d6e7cc8e942

import Mathlib
set_option autoImplicit false

theorem solution (x : ℝ) (N : ℕ) (J J' : ℕ → ℝ)
    (l r l' r' : ℕ → ℝ → ℝ)
    (hJ : ∀ n < N,J n = J' n)
    (hl : ∀ n < N,∀ z,l n z = l' n z) (hr : ∀ n < N,∀ z,r n z = r' n z)
    (L R L' R' : ℝ → ℝ) (hL : ∀ z,L z = L' z) (hR : ∀ z,R z = R' z) :
    let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
    let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
    ((∑ j ∈ Finset.range N,l j (z j))+L (z N) = (∑ j ∈ Finset.range N,l' j (z' j))+L' (z' N)) ∧
    ((∑ j ∈ Finset.range N,r j (z j))+R (z N) = (∑ j ∈ Finset.range N,r' j (z' j))+R' (z' N)) := by
  dsimp only
  let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
  let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
  have hz : ∀ n ≤ N,z n = z' n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have h := Nat.lt_of_succ_le hn
      change z n+J n-l n (z n)+r n (z n) = z' n+J' n-l' n (z' n)+r' n (z' n)
      rw [ih h.le,hJ n h,hl n h,hr n h]
  have hsum (A B : ℕ → ℝ → ℝ) (h : ∀ n < N, ∀ q,A n q = B n q) :
      (∑ j ∈ Finset.range N,A j (z j)) = ∑ j ∈ Finset.range N,B j (z' j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have H := Finset.mem_range.mp hj
    rw [h j H,hz j H.le]
  change ((∑ j ∈ Finset.range N,l j (z j))+L (z N) = (∑ j ∈ Finset.range N,l' j (z' j))+L' (z' N)) ∧
    ((∑ j ∈ Finset.range N,r j (z j))+R (z N) = (∑ j ∈ Finset.range N,r' j (z' j))+R' (z' N))
  rw [hsum l l' hl,hsum r r' hr,hz N le_rfl,hL,hR]
  exact ⟨rfl,rfl⟩
