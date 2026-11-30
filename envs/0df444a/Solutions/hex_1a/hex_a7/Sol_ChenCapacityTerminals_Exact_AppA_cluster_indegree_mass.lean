-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.cluster_indegree_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:09.814009+00:00
-- url     : https://prove2.me/submissions/c6e3e54f-966b-4433-9858-698f2bb5e192

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution (k b c : ℕ) (hb : 1 ≤ b) :
    -- a cluster vertex at position p receives one cycle arc, one matching arc per offset (c of them),
    -- and, at position zero only, one arc from each of the c anchors
    let deg : ℕ → ℕ := fun p => 1 + c + if p = 0 then c else 0
    -- its indegree-plus-one mass is (c + 2) b + c ...
    ((range b).sum fun p => 1 + deg p) = (c + 2) * b + c ∧
    -- ... the whole target side S has mass k ((c + 2) b + c) ...
    ((range k).sum fun _ => (range b).sum fun p => 1 + deg p) = k * ((c + 2) * b + c) ∧
    -- ... and with c = 64 the indegrees are 65, and 129 at position zero
    (c = 64 → (∀ p, p ≠ 0 → deg p = 65) ∧ deg 0 = 129) := by
  intro deg
  have hsum : ((range b).sum fun p => 1 + deg p) = (c + 2) * b + c := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [sum_range_succ']
    have : ∀ i ∈ range b', 1 + deg (i + 1) = c + 2 := by
      intro i _; simp only [deg, Nat.succ_ne_zero, if_false]; omega
    rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul]
    simp only [deg, if_true]
    ring
  refine ⟨hsum, ?_, ?_⟩
  · rw [sum_const, card_range, smul_eq_mul, hsum]
  · intro hc
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [deg, hp, if_false]; omega
    · simp only [deg, if_true]; omega
