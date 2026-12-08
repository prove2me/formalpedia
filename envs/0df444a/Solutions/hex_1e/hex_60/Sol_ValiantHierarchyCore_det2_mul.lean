-- Prove2me | solution 1 for ValiantHierarchyCore.det2_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:52:42.212164+00:00
-- url     : https://prove2.me/submissions/5e808ce6-f2bd-4300-aed5-b27447cc5191

import Definitions.hex_cd.hex_ec.Def_ValiantHierarchyCore_8VAS9J

open ValiantHierarchyCore

theorem solution (M N : Mat2) : det2 (mul2 M N) = det2 M * det2 N := by
  unfold det2 mul2
  dsimp only
  have hL : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) -
            (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
            (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) := by
    have expand1 : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) =
        M.a * N.a * (M.c * N.b) + M.a * N.a * (M.d * N.d) +
        M.b * N.c * (M.c * N.b) + M.b * N.c * (M.d * N.d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have expand2 : (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
        M.a * N.b * (M.c * N.a) + M.a * N.b * (M.d * N.c) +
        M.b * N.d * (M.c * N.a) + M.b * N.d * (M.d * N.c) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have expandR : (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) =
        M.a * M.d * (N.a * N.d) - M.a * M.d * (N.b * N.c) -
        (M.b * M.c * (N.a * N.d) - M.b * M.c * (N.b * N.c)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : M.a * N.a * (M.c * N.b) = M.a * N.b * (M.c * N.a) := by
      calc M.a * N.a * (M.c * N.b)
          = M.a * (N.a * (M.c * N.b)) := Int.mul_assoc _ _ _
        _ = M.a * (M.c * (N.a * N.b)) := by rw [← Int.mul_assoc N.a M.c N.b, Int.mul_comm N.a M.c, Int.mul_assoc]
        _ = M.a * (M.c * (N.b * N.a)) := by rw [Int.mul_comm N.a N.b]
        _ = M.a * (N.b * (M.c * N.a)) := by rw [← Int.mul_assoc M.c N.b N.a, Int.mul_comm M.c N.b, Int.mul_assoc]
        _ = M.a * N.b * (M.c * N.a) := (Int.mul_assoc _ _ _).symm
    have t2 : M.b * N.c * (M.d * N.d) = M.b * N.d * (M.d * N.c) := by
      calc M.b * N.c * (M.d * N.d)
          = M.b * (N.c * (M.d * N.d)) := Int.mul_assoc _ _ _
        _ = M.b * (M.d * (N.c * N.d)) := by rw [← Int.mul_assoc N.c M.d N.d, Int.mul_comm N.c M.d, Int.mul_assoc]
        _ = M.b * (M.d * (N.d * N.c)) := by rw [Int.mul_comm N.c N.d]
        _ = M.b * (N.d * (M.d * N.c)) := by rw [← Int.mul_assoc M.d N.d N.c, Int.mul_comm M.d N.d, Int.mul_assoc]
        _ = M.b * N.d * (M.d * N.c) := (Int.mul_assoc _ _ _).symm
    have t3 : M.a * N.a * (M.d * N.d) = M.a * M.d * (N.a * N.d) := by
      calc M.a * N.a * (M.d * N.d)
          = M.a * (N.a * (M.d * N.d)) := Int.mul_assoc _ _ _
        _ = M.a * (M.d * (N.a * N.d)) := by rw [← Int.mul_assoc N.a M.d N.d, Int.mul_comm N.a M.d, Int.mul_assoc]
        _ = M.a * M.d * (N.a * N.d) := (Int.mul_assoc _ _ _).symm
    have t4 : M.b * N.c * (M.c * N.b) = M.b * M.c * (N.b * N.c) := by
      calc M.b * N.c * (M.c * N.b)
          = M.b * (N.c * (M.c * N.b)) := Int.mul_assoc _ _ _
        _ = M.b * (M.c * (N.c * N.b)) := by rw [← Int.mul_assoc N.c M.c N.b, Int.mul_comm N.c M.c, Int.mul_assoc]
        _ = M.b * (M.c * (N.b * N.c)) := by rw [Int.mul_comm N.c N.b]
        _ = M.b * M.c * (N.b * N.c) := (Int.mul_assoc _ _ _).symm
    have t5 : M.a * N.b * (M.d * N.c) = M.a * M.d * (N.b * N.c) := by
      calc M.a * N.b * (M.d * N.c)
          = M.a * (N.b * (M.d * N.c)) := Int.mul_assoc _ _ _
        _ = M.a * (M.d * (N.b * N.c)) := by rw [← Int.mul_assoc N.b M.d N.c, Int.mul_comm N.b M.d, Int.mul_assoc]
        _ = M.a * M.d * (N.b * N.c) := (Int.mul_assoc _ _ _).symm
    have t6 : M.b * N.d * (M.c * N.a) = M.b * M.c * (N.a * N.d) := by
      calc M.b * N.d * (M.c * N.a)
          = M.b * (N.d * (M.c * N.a)) := Int.mul_assoc _ _ _
        _ = M.b * (M.c * (N.d * N.a)) := by rw [← Int.mul_assoc N.d M.c N.a, Int.mul_comm N.d M.c, Int.mul_assoc]
        _ = M.b * (M.c * (N.a * N.d)) := by rw [Int.mul_comm N.d N.a]
        _ = M.b * M.c * (N.a * N.d) := (Int.mul_assoc _ _ _).symm
    rw [expand1, expand2, expandR, t1, t2, t3, t4, t5, t6]
    omega
  exact hL
