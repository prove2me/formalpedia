-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.all_N_karamata_abel_summation_majorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:16:39.549829+00:00
-- url     : https://prove2.me/submissions/6243014b-d619-410d-b1b3-73aaaffb96dc

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_9f.hex_fa.Thm_ShapiroKaramataAczelVascGeometry_sum1_nonneg

open ShapiroKaramataAczelVascGeometry

theorem solution (c x y : Nat → Int) (N : Nat) :
    sum1 (fun i => c i * (x i - y i)) (N + 1)
      = c (N + 1) * (sum1 x (N + 1) - sum1 y (N + 1))
        + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N ∧
    ((∀ k, 1 ≤ k → k ≤ N → c (k + 1) ≤ c k) →
     (∀ k, 1 ≤ k → k ≤ N → sum1 y k ≤ sum1 x k) →
     sum1 x (N + 1) = sum1 y (N + 1) →
     0 ≤ sum1 (fun i => c i * (x i - y i)) (N + 1)) := by
  have hid : ∀ m : Nat,
      sum1 (fun i => c i * (x i - y i)) (m + 1)
        = c (m + 1) * (sum1 x (m + 1) - sum1 y (m + 1))
          + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr =>
      have h1 : sum1 (fun i => c i * (x i - y i)) (r + 2)
          = sum1 (fun i => c i * (x i - y i)) (r + 1) + c (r + 2) * (x (r + 2) - y (r + 2)) := rfl
      have h2 : sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) (r + 1)
          = sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) r
            + (c (r + 1) - c (r + 2)) * (sum1 x (r + 1) - sum1 y (r + 1)) := rfl
      have hx : sum1 x (r + 2) = sum1 x (r + 1) + x (r + 2) := rfl
      have hy : sum1 y (r + 2) = sum1 y (r + 1) + y (r + 2) := rfl
      rw [h1, h2, ihr, hx, hy]; grind
  refine ⟨hid N, ?_⟩
  intro hc hpref htot
  rw [hid N, htot]
  have hnn : 0 ≤ sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N :=
    sum1_nonneg N (fun k hk1 hkN =>
      Int.mul_nonneg (by have := hc k hk1 hkN; omega) (by have := hpref k hk1 hkN; omega))
  grind
