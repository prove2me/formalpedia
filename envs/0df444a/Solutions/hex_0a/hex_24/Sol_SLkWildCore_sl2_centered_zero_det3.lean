-- Prove2me | solution 1 for SLkWildCore.sl2_centered_zero_det3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:19:33.117006+00:00
-- url     : https://prove2.me/submissions/ed6bd025-3778-442a-b28a-4850fd1717b5

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (a b c d f g h i : Int)
    (hNW : det2 a b d 0 = 1) (hNE : det2 b c 0 f = 1)
    (hSW : det2 d 0 g h = 1) (hSE : det2 0 f h i = 1) :
    det3 a b c d 0 f g h i = a + c + g + i := by
  unfold det2 at hNW hNE hSW hSE
  unfold det3
  have hbd : b * d = -1 := by omega
  have hbf : b * f = 1 := by omega
  have hdh : d * h = 1 := by omega
  have hfh : f * h = -1 := by omega
  have t1 : b * (d * i) = (b * d) * i := by rw [Int.mul_assoc]
  have t2 : b * (f * g) = (b * f) * g := by rw [Int.mul_assoc]
  simp only [Int.zero_mul, Int.zero_sub, Int.sub_zero, Int.mul_sub]
  rw [t1, t2, hbd, hbf, hdh, hfh]
  omega
