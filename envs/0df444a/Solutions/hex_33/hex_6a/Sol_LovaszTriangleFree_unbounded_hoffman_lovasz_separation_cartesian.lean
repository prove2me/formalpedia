-- Prove2me | solution 1 for LovaszTriangleFree.unbounded_hoffman_lovasz_separation_cartesian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:47:27.759403+00:00
-- url     : https://prove2.me/submissions/b068167b-cd99-4c13-8510-a540fd24ff2d

import Mathlib
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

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
  intro denom deg
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  have h4 : (4:Nat) ^ (j+1) = 2 ^ (j+1) * 2 ^ (j+1) := by
    rw [← mul_pow]; norm_num
  have h2 : 2 ^ (j+1+1) = 2 * 2 ^ (j+1) := by ring
  have h2' : 2 ^ (j+1-1) * 2 = 2 ^ (j+1) := by
    rw [Nat.add_sub_cancel, ← pow_succ]
  have hp : 4 ≤ 2 ^ (j+1) := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set t := 2 ^ (j+1) with ht
  have hMM : M * 2 ≤ t := by omega
  simp only [denom, deg]
  rw [h2, h4]
  rw [h4] at hm
  refine ⟨?_, ?_, ?_⟩
  · have : 2 * t ≤ t * t + 2 := by nlinarith
    omega
  · have : 0 < 2 * t - 1 := by omega
    have e1 : (m + (2 * t - 1) + (t * t + 1 + m)) = 2 * (m + (2 * t - 1)) + (t*t + 2 - 2*t) := by
      have : 2 * t ≤ t * t + 2 := by nlinarith
      omega
    rw [e1]
    have h3 : 2 * t ≤ t * t + 2 := by nlinarith
    have h5 : 0 < t * t + 2 - 2 * t := by nlinarith [Nat.sub_add_cancel h3]
    have : r * (t*t+2) ≤ m := hm
    -- r*(2*den + x) < (2r+1)*den  ⇔ r*x < den
    have h6 : r * (t * t + 2 - 2 * t) ≤ r * (t*t+2) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · have : M * (2 * t - 1) < t * t + 2 * t := by
      have : M * (2*t-1) ≤ M * (2*t) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have e : t * (t + 2) = t * t + 2 * t := by ring
    omega
