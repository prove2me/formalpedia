-- Prove2me | solution 1 for TwinModuleCore.windmill_cone_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:20:58.38475+00:00
-- url     : https://prove2.me/submissions/aab9736e-e44c-4912-b489-5a25942eb16c

theorem solution (r m : Nat) (hm : 1 ≤ m) :
    r + r * (m - 1) + 1 = 1 + r * m := by
  have hrm : r * (m - 1) + r = r * m := by
    have h1 : m - 1 + 1 = m := by omega
    calc
      r * (m - 1) + r = r * (m - 1) + r * 1 := by rw [Nat.mul_one]
      _ = r * (m - 1 + 1) := (Nat.mul_add r (m - 1) 1).symm
      _ = r * m := by rw [h1]
  omega
