-- Prove2me | solution 1 for SpectralBraess.localization_root_bracketing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:07:25.370225+00:00
-- url     : https://prove2.me/submissions/9a2a2aba-d583-4c53-9711-f28a1b28ea9c

theorem solution (r a b : Int) (hr : 2 ≤ r) (ha : 0 < a) (hab : a < b) :
    (0 < 2 * (b - a)) ∧
    ((2 * b - r * a) * 1 - 4 * b + 2 * (b - a) = -(a * (r + 2))) ∧
    (-(a * (r + 2)) < 0) := by
  have hprod : 0 < a * (r + 2) := Int.mul_pos ha (by omega)
  have h1 : (2 * b - r * a) * 1 - 4 * b + 2 * (b - a) = -(a * (r + 2)) := by
    rw [Int.mul_one, Int.mul_add, Int.mul_comm r a]; omega
  refine ⟨by omega, h1, by omega⟩
