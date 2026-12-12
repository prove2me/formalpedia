-- Prove2me | solution 1 for BealCycle19.ell17_q11_universal_kill_d7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:28:27.627528+00:00
-- url     : https://prove2.me/submissions/caa8b3d8-ef45-4efb-bf17-11049a88cc3e

theorem solution (a11 : Int)
    (hhasse : a11 * a11 ≤ 44) (htors : (12 - a11) % 3 = 0) :
    a11 % 17 ≠ 1 ∧ a11 % 17 ≠ 16 ∧
    (12 : Int) % 17 ≠ 1 ∧ (12 : Int) % 17 ≠ 16 ∧
    (-12 : Int) % 17 ≠ 1 ∧ (-12 : Int) % 17 ≠ 16 := by
  have hhi : a11 ≤ 6 := by
    if h : a11 ≥ 7 then
      have hsq : 7 * 7 ≤ a11 * a11 := Int.mul_le_mul h h (by omega) (by omega)
      omega
    else omega
  have hlo : -6 ≤ a11 := by
    if h : a11 ≤ -7 then
      have hn : 7 ≤ -a11 := by omega
      have hsq : 7 * 7 ≤ (-a11) * (-a11) := Int.mul_le_mul hn hn (by omega) (by omega)
      have heq : (-a11) * (-a11) = a11 * a11 := Int.neg_mul_neg a11 a11
      omega
    else omega
  omega
