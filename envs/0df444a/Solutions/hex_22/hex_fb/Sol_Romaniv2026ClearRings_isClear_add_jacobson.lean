-- Prove2me | solution 1 for Romaniv2026ClearRings.isClear_add_jacobson
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:49:17.06476+00:00
-- url     : https://prove2.me/submissions/7e27739f-d459-4ac4-8524-b1dfbcb633ca

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [Ring R] {p j : R} (hp : IsClear p)
    (hj : j ∈ Ideal.jacobson (⊥ : Ideal R)) : IsClear (p + j) := by
  obtain ⟨r, u, hr, hu, rfl⟩ := hp
  refine ⟨r, u + j, hr, ?_, by abel⟩
  obtain ⟨w, hw⟩ := hu
  set v : R := ↑(w⁻¹) with hv
  have huv : (w : R) * v = 1 := by simp [hv]
  have hvu : v * (w : R) = 1 := by simp [hv]
  obtain ⟨z, hz⟩ := (Ideal.mem_jacobson_iff.mp hj) v
  have hz0 : z * v * j + z - 1 = 0 := by simpa using hz
  have hmem : z - 1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
    have h1 : z - 1 = -((z * v) * j) := by
      rw [eq_neg_iff_add_eq_zero]; rw [hz0.symm]; abel
    rw [h1]
    exact Ideal.neg_mem_iff _ |>.mpr (Ideal.mul_mem_left _ _ hj)
  obtain ⟨z', hz'⟩ := (Ideal.mem_jacobson_iff.mp hmem) 1
  have hz'0 : z' * 1 * (z - 1) + z' - 1 = 0 := by simpa using hz'
  have hz3 : z' * z = 1 := by
    have : z' * z = z' * 1 * (z - 1) + z' := by noncomm_ring
    rw [this]; rw [sub_eq_zero] at hz'0; exact hz'0
  have hz4 : z * (v * j + 1) = 1 := by
    have : z * (v * j + 1) = z * v * j + z := by noncomm_ring
    rw [this]; rwa [sub_eq_zero] at hz0
  have hzz : z' = v * j + 1 := by
    calc z' = z' * (z * (v * j + 1)) := by rw [hz4, mul_one]
      _ = (z' * z) * (v * j + 1) := by rw [mul_assoc]
      _ = v * j + 1 := by rw [hz3, one_mul]
  have hU : IsUnit (v * j + 1) := by
    refine ⟨⟨v * j + 1, z, ?_, ?_⟩, rfl⟩
    · have h := hz3; rw [hzz] at h; exact h
    · exact hz4
  have : (w : R) * (v * j + 1) = (w : R) + j := by
    rw [mul_add, ← mul_assoc, huv, one_mul, mul_one, add_comm]
  rw [← hw, ← this]
  exact (Units.isUnit w).mul hU
