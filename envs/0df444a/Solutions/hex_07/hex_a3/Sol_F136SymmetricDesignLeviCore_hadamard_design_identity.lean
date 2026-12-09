-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.hadamard_design_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:14:33.517972+00:00
-- url     : https://prove2.me/submissions/c5147601-ecd5-4323-885d-b5fe7f044bbd

theorem solution (t : Int) :
    (t - 1) * ((4 * t - 1) - 1) = (2 * t - 1) * ((2 * t - 1) - 1) := by
  have h1 : (t - 1) * (4 * t - 2) = 4 * (t * t) - 6 * t + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul]
    have ha : t * (4 * t) = 4 * (t * t) := by
      rw [← Int.mul_assoc, Int.mul_comm t 4, Int.mul_assoc]
    have hb : t * 2 = 2 * t := Int.mul_comm t 2
    rw [ha, hb]
    omega
  have h2 : (2 * t - 1) * (2 * t - 2) = 4 * (t * t) - 6 * t + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul]
    have hc : (2 : Int) * 2 = 4 := rfl
    have ha : (2 * t) * (2 * t) = 4 * (t * t) := by
      rw [Int.mul_assoc, ← Int.mul_assoc t 2 t, Int.mul_comm t 2, Int.mul_assoc, ← Int.mul_assoc 2 2 _, hc]
    have hb : (2 * t) * 2 = 4 * t := by
      rw [Int.mul_assoc, Int.mul_comm t 2, ← Int.mul_assoc, hc]
    rw [ha, hb]
    omega
  have hv : (4 * t - 1) - 1 = 4 * t - 2 := by omega
  have hk : (2 * t - 1) - 1 = 2 * t - 2 := by omega
  rw [hv, hk, h1, h2]
