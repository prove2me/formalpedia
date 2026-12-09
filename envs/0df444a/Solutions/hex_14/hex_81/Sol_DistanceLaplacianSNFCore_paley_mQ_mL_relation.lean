-- Prove2me | solution 1 for DistanceLaplacianSNFCore.paley_mQ_mL_relation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:54:19.439805+00:00
-- url     : https://prove2.me/submissions/55eab82e-5c29-426f-be28-2a13a4d62783

theorem solution (t : Nat) (ht : 1 <= t) :
    (36 * t * t - 19 * t + 2) + 36 * t = (4 * t + 1) * (9 * t + 2) := by
  have h1 : 19 * t <= 36 * (t * t) := by
    have hmul : t <= t * t := by
      have := Nat.mul_le_mul_left t ht
      simpa using this
    have h36 : 36 * t <= 36 * (t * t) := Nat.mul_le_mul_left 36 hmul
    omega
  have hR : (4 * t + 1) * (9 * t + 2) = 36 * (t * t) + 17 * t + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have h49 : 4 * t * (9 * t) = 36 * (t * t) := by
      calc 4 * t * (9 * t) = 4 * (t * (9 * t)) := Nat.mul_assoc 4 t (9 * t)
        _ = 4 * ((9 * t) * t) := by rw [Nat.mul_comm t (9 * t)]
        _ = 4 * (9 * (t * t)) := by rw [Nat.mul_assoc 9 t t]
        _ = 36 * (t * t) := by rw [← Nat.mul_assoc]
    omega
  have h36tt : 36 * t * t = 36 * (t * t) := Nat.mul_assoc 36 t t
  rw [hR, h36tt]
  omega
