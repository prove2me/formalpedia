-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.all_N_karamata_abel_summation_majorization
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:15:16.073878+00:00
-- url     : https://prove2.me/submissions/bfc588eb-727f-4f20-b6ca-2889747df529

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (c x y : Nat → Int) (N : Nat) :
    sum1 (fun i => c i * (x i - y i)) (N + 1)
      = c (N + 1) * (sum1 x (N + 1) - sum1 y (N + 1))
        + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N ∧
    ((∀ k, 1 ≤ k → k ≤ N → c (k + 1) ≤ c k) →
     (∀ k, 1 ≤ k → k ≤ N → sum1 y k ≤ sum1 x k) →
     sum1 x (N + 1) = sum1 y (N + 1) →
     0 ≤ sum1 (fun i => c i * (x i - y i)) (N + 1)) := by
  have hs : ∀ (f : Nat → Int) (n : Nat), (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n := by
    intro f n
    induction n with
    | zero => intro _; simp [sum1]
    | succ n ih =>
      intro h
      simp only [sum1]
      have := ih (fun k h1 h2 => h k h1 (by omega))
      have := h (n + 1) (by omega) (Nat.le_refl _)
      omega
  have key : ∀ N, sum1 (fun i => c i * (x i - y i)) (N + 1) = c (N + 1) * (sum1 x (N + 1) - sum1 y (N + 1)) + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N := by
    intro N
    induction N with
    | zero => simp only [sum1]; grind
    | succ N ih =>
      rw [show sum1 (fun i => c i * (x i - y i)) (N + 1 + 1) = sum1 (fun i => c i * (x i - y i)) (N + 1) + c (N + 1 + 1) * (x (N + 1 + 1) - y (N + 1 + 1)) from rfl, ih,
          show sum1 x (N + 1 + 1) = sum1 x (N + 1) + x (N + 1 + 1) from rfl,
          show sum1 y (N + 1 + 1) = sum1 y (N + 1) + y (N + 1 + 1) from rfl,
          show sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) (N + 1) = sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N + (c (N + 1) - c (N + 1 + 1)) * (sum1 x (N + 1) - sum1 y (N + 1)) from rfl]
      grind
  refine ⟨key N, fun hc hxy htot => ?_⟩
  rw [key N, htot, Int.sub_self, Int.mul_zero, Int.zero_add]
  apply hs
  intro k h1 h2
  exact Int.mul_nonneg (by have := hc k h1 h2; omega) (by have := hxy k h1 h2; omega)
