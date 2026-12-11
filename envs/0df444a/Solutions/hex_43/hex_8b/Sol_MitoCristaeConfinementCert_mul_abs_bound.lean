-- Prove2me | solution 1 for MitoCristaeConfinementCert.mul_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:39:38.99642+00:00
-- url     : https://prove2.me/submissions/d68f0179-408f-4ff3-96e6-bf48f0ec1d5e

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2
import Theorems.hex_08.hex_e8.Thm_MitoCristaeConfinementCert_abs_bound_of_sq_le
import Theorems.hex_fc.hex_af.Thm_MitoCristaeConfinementCert_int_sq_nonneg

open MitoCristaeConfinementCert

theorem solution (x y A B : Int) (hA : 0 <= A) (hB : 0 <= B)
    (hx : -A <= x /\ x <= A) (hy : -B <= y /\ y <= B) :
    -(A * B) <= x * y /\ x * y <= A * B := by
  have hx2 : x * x <= A * A := by
    by_cases h : 0 <= x
    · have h1 := Int.mul_le_mul_of_nonneg_left hx.2 h
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hA
      omega
    · have hn : 0 <= -x := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left (show -x <= A by omega) hn
      have h2 := Int.mul_le_mul_of_nonneg_right (show -x <= A by omega) hA
      rw [Int.neg_mul_neg] at h1
      omega
  have hy2 : y * y <= B * B := by
    by_cases h : 0 <= y
    · have h1 := Int.mul_le_mul_of_nonneg_left hy.2 h
      have h2 := Int.mul_le_mul_of_nonneg_right hy.2 hB
      omega
    · have hn : 0 <= -y := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left (show -y <= B by omega) hn
      have h2 := Int.mul_le_mul_of_nonneg_right (show -y <= B by omega) hB
      rw [Int.neg_mul_neg] at h1
      omega
  have hxy2 : (x * y) * (x * y) <= (A * B) * (A * B) := by
    have hL : (x * y) * (x * y) = (x * x) * (y * y) := by
      calc (x * y) * (x * y) = x * (y * (x * y)) := Int.mul_assoc _ _ _
        _ = x * ((y * x) * y) := by rw [← Int.mul_assoc y x y]
        _ = x * ((x * y) * y) := by rw [Int.mul_comm y x]
        _ = x * (x * (y * y)) := by rw [Int.mul_assoc x y y]
        _ = (x * x) * (y * y) := (Int.mul_assoc x x (y * y)).symm
    have hR : (A * B) * (A * B) = (A * A) * (B * B) := by
      calc (A * B) * (A * B) = A * (B * (A * B)) := Int.mul_assoc _ _ _
        _ = A * ((B * A) * B) := by rw [← Int.mul_assoc B A B]
        _ = A * ((A * B) * B) := by rw [Int.mul_comm B A]
        _ = A * (A * (B * B)) := by rw [Int.mul_assoc A B B]
        _ = (A * A) * (B * B) := (Int.mul_assoc A A (B * B)).symm
    have h1 : (x * x) * (y * y) <= (A * A) * (y * y) :=
      Int.mul_le_mul_of_nonneg_right hx2 (int_sq_nonneg y)
    have h2 : (A * A) * (y * y) <= (A * A) * (B * B) :=
      Int.mul_le_mul_of_nonneg_left hy2 (int_sq_nonneg A)
    rw [hL, hR]
    omega
  exact abs_bound_of_sq_le (x * y) (A * B) (Int.mul_nonneg hA hB) hxy2
