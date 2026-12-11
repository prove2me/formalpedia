-- Prove2me | solution 1 for NazarovShcheglovaSharp.T35_n3_quadratic_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:26:35.491128+00:00
-- url     : https://prove2.me/submissions/1bd4f436-ab9d-4d9f-83a9-a9f2526d8f77

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (x D : Int) :
    138 * (34 * (D * D) - 128 * (D * x) + 138 * (x * x)) =
    (138 * x - 64 * D) * (138 * x - 64 * D) + 596 * (D * D) := by
  have h1 : (138 * x - 64 * D) * (138 * x - 64 * D) =
      19044 * (x * x) - 17664 * (D * x) + 4096 * (D * D) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a : 138 * x * (138 * x) = 19044 * (x * x) := by
      have : 138 * x * (138 * x) = (138 * 138) * (x * x) := by ac_rfl
      rw [this]; rfl
    have b : 138 * x * (64 * D) = 8832 * (D * x) := by
      have : 138 * x * (64 * D) = (138 * 64) * (D * x) := by ac_rfl
      rw [this]; rfl
    have c : 64 * D * (138 * x) = 8832 * (D * x) := by
      have : 64 * D * (138 * x) = (64 * 138) * (D * x) := by ac_rfl
      rw [this]; rfl
    have d : 64 * D * (64 * D) = 4096 * (D * D) := by
      have : 64 * D * (64 * D) = (64 * 64) * (D * D) := by ac_rfl
      rw [this]; rfl
    omega
  rw [h1, Int.mul_add, Int.mul_sub]
  have e1 : 138 * (34 * (D * D)) = 4692 * (D * D) := by
    have : 138 * (34 * (D * D)) = (138 * 34) * (D * D) := by ac_rfl
    rw [this]; rfl
  have e2 : 138 * (128 * (D * x)) = 17664 * (D * x) := by
    have : 138 * (128 * (D * x)) = (138 * 128) * (D * x) := by ac_rfl
    rw [this]; rfl
  have e3 : 138 * (138 * (x * x)) = 19044 * (x * x) := by
    have : 138 * (138 * (x * x)) = (138 * 138) * (x * x) := by ac_rfl
    rw [this]; rfl
  omega
