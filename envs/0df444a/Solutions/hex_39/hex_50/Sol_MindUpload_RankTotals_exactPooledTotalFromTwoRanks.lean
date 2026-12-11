-- Prove2me | solution 1 for MindUpload.RankTotals.exactPooledTotalFromTwoRanks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:44:38.046927+00:00
-- url     : https://prove2.me/submissions/24a51ea8-758d-4053-b54c-4a853969bad9

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace MindUpload.RankTotals

lemma blk_exists (k a b S : ℕ) (hab : a ≤ b) (h1 : k * a ≤ S) (h2 : S ≤ k * b) :
    ∃ x : List ℕ, x.length = k ∧ x.sum = S ∧ ∀ v ∈ x, a ≤ v ∧ v ≤ b := by
  induction k generalizing S with
  | zero => exact ⟨[], rfl, by simp at h2; simp [h2], by simp⟩
  | succ k ih =>
    have e1 : (k+1) * a = k * a + a := by ring
    have e2 : (k+1) * b = k * b + b := by ring
    rw [e1] at h1; rw [e2] at h2
    have hka : k * a ≤ k * b := Nat.mul_le_mul_left k hab
    obtain ⟨x, hx1, hx2, hx3⟩ := ih (S - max a (S - k * b)) (by omega) (by omega)
    refine ⟨max a (S - k * b) :: x, by simp [hx1], by simp [hx2]; omega, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · exact hx3 v hv

lemma blk_bounds (x : List ℕ) (a b : ℕ) (h : ∀ v ∈ x, a ≤ v ∧ v ≤ b) :
    x.length * a ≤ x.sum ∧ x.sum ≤ x.length * b := by
  induction x with
  | nil => simp
  | cons v t ih =>
    have := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hv := h v (List.mem_cons_self)
    simp only [List.length_cons, List.sum_cons]
    obtain ⟨t1, t2⟩ := this
    obtain ⟨v1, v2⟩ := hv
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul]; omega
    · rw [Nat.add_mul]; omega

theorem main_aux
    (k m n L q r U T : ℕ) (hL : L ≤ q) (hq : q ≤ r) (hU : r ≤ U) :
    (∃ x y z : List ℕ, x.length = k ∧ y.length = m ∧ z.length = n ∧
      x.sum + y.sum + z.sum + q + r = T ∧
      (∀ v ∈ x, L ≤ v ∧ v ≤ q) ∧
      (∀ v ∈ y, q ≤ v ∧ v ≤ r) ∧
      (∀ v ∈ z, r ≤ v ∧ v ≤ U)) ↔
    k*L + m*q + n*r + q + r ≤ T ∧ T ≤ k*q + m*r + n*U + q + r := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hT, h1, h2, h3⟩
    have a := blk_bounds x _ _ h1
    have b := blk_bounds y _ _ h2
    have c := blk_bounds z _ _ h3
    rw [hx] at a; rw [hy] at b; rw [hz] at c
    omega
  · rintro ⟨h1, h2⟩
    -- choose sums sx, sy, sz
    have e1 : k*L ≤ k*q := Nat.mul_le_mul_left k hL
    have e2 : m*q ≤ m*r := Nat.mul_le_mul_left m hq
    have e3 : n*r ≤ n*U := Nat.mul_le_mul_left n hU
    have key : ∃ sx sy sz : ℕ, k*L ≤ sx ∧ sx ≤ k*q ∧ m*q ≤ sy ∧ sy ≤ m*r ∧
        n*r ≤ sz ∧ sz ≤ n*U ∧ sx + sy + sz + q + r = T := by
      refine ⟨k*L + min (T - (k*L + m*q + n*r + q + r)) (k*q - k*L),
        m*q + min (T - (k*L + m*q + n*r + q + r) - min (T - (k*L + m*q + n*r + q + r)) (k*q - k*L)) (m*r - m*q),
        n*r + (T - (k*L + m*q + n*r + q + r) - min (T - (k*L + m*q + n*r + q + r)) (k*q - k*L)
          - min (T - (k*L + m*q + n*r + q + r) - min (T - (k*L + m*q + n*r + q + r)) (k*q - k*L)) (m*r - m*q)),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    obtain ⟨sx, sy, sz, a1, a2, b1, b2, c1, c2, hs⟩ := key
    obtain ⟨x, hx1, hx2, hx3⟩ := blk_exists k L q sx hL a1 a2
    obtain ⟨y, hy1, hy2, hy3⟩ := blk_exists m q r sy hq b1 b2
    obtain ⟨z, hz1, hz2, hz3⟩ := blk_exists n r U sz hU c1 c2
    exact ⟨x, y, z, hx1, hy1, hz1, by omega, hx3, hy3, hz3⟩

end MindUpload.RankTotals

theorem solution
    (k m n L q r U T : ℕ) (hL : L ≤ q) (hq : q ≤ r) (hU : r ≤ U) :
    (∃ x y z : List ℕ, x.length = k ∧ y.length = m ∧ z.length = n ∧
      x.sum + y.sum + z.sum + q + r = T ∧
      (∀ v ∈ x, L ≤ v ∧ v ≤ q) ∧
      (∀ v ∈ y, q ≤ v ∧ v ≤ r) ∧
      (∀ v ∈ z, r ≤ v ∧ v ≤ U)) ↔
    k*L + m*q + n*r + q + r ≤ T ∧ T ≤ k*q + m*r + n*U + q + r :=
  MindUpload.RankTotals.main_aux k m n L q r U T hL hq hU
