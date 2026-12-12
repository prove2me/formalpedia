-- Prove2me | solution 2 for LovaszTriangleFree.unbounded_hoffman_lovasz_separation_cartesian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:48:59.664622+00:00
-- url     : https://prove2.me/submissions/e4600b82-20b0-42c8-a404-8b903e850ddb

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution
    (k m r M : Nat)
    (hk : 2 ≤ k)
    (hm : r * (4 ^ k + 2) ≤ m)
    (hM : M ≤ 2 ^ (k - 1)) :
    let denom := m + (2 ^ (k + 1) - 1)
    let deg := 4 ^ k + 1 + m
    (denom + deg = 2 * denom + (4 ^ k + 2 - 2 ^ (k + 1))) ∧
    (r * (denom + deg) < (2 * r + 1) * denom) ∧
    (M * (2 ^ (k + 1) - 1) < 2 ^ k * (2 ^ k + 2)) := by
  have h4all : ∀ j : Nat, 4 ^ j = 2 ^ j * 2 ^ j := by
    intro j
    induction j with
    | zero => rfl
    | succ s ih =>
      rw [Nat.pow_succ 4 s, ih, Nat.pow_succ 2 s]
      grind
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := h4all k
  have h2kp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2km1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ j =>
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
  have hpow4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2le4 : 2 ^ (k + 1) ≤ 4 ^ k := by
    have hmul : 4 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hpow4
    omega
  have hden_pos : 7 ≤ 2 ^ (k + 1) - 1 := by omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · omega
  · have hsub_le : 4 ^ k + 2 - 2 ^ (k + 1) ≤ 4 ^ k + 2 := by omega
    have hrm : r * (4 ^ k + 2 - 2 ^ (k + 1)) ≤ r * (4 ^ k + 2) :=
      Nat.mul_le_mul_left r hsub_le
    have h1 : m + (2 ^ (k + 1) - 1) + (4 ^ k + 1 + m) =
        2 * (m + (2 ^ (k + 1) - 1)) + (4 ^ k + 2 - 2 ^ (k + 1)) := by omega
    rw [h1, Nat.mul_add]
    have h2 : r * (2 * (m + (2 ^ (k + 1) - 1))) = 2 * r * (m + (2 ^ (k + 1) - 1)) := by grind
    have h3 : (2 * r + 1) * (m + (2 ^ (k + 1) - 1)) =
        2 * r * (m + (2 ^ (k + 1) - 1)) + (m + (2 ^ (k + 1) - 1)) := by grind
    omega
  · have hstep1 : M * (2 ^ (k + 1) - 1) ≤ 2 ^ (k - 1) * (2 ^ (k + 1) - 1) :=
      Nat.mul_le_mul_right (2 ^ (k + 1) - 1) hM
    have hstep2 : 2 ^ (k - 1) * (2 ^ (k + 1) - 1) < 2 ^ (k - 1) * (2 ^ (k + 1)) := by
      have hpos_km1 : 0 < 2 ^ (k - 1) := by
        have h1le : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by omega)
        omega
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos_km1
    have hstep3 : 2 ^ (k - 1) * 2 ^ (k + 1) = 2 ^ k * 2 ^ k := by
      rw [h2kp1, h2km1]
      grind
    have hstep4 : 2 ^ k * 2 ^ k < 2 ^ k * (2 ^ k + 2) := by
      rw [Nat.mul_add]
      omega
    omega
