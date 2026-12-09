-- Prove2me | solution 1 for MagneticMedianPlatonic.thm5_real_integrality_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:00:27.378966+00:00
-- url     : https://prove2.me/submissions/426cf62c-713a-4aaa-98f0-a5f993578d4d

theorem solution (r c : Int) (hr : 2 ≤ r) :
    c * c * (r + 1) ≠ 2 := by
  intro h
  have h1_or_0 : c = 0 ∨ 1 ≤ c * c := by
    have htri : c ≤ -1 ∨ c = 0 ∨ 1 ≤ c := by omega
    rcases htri with hm1 | rfl | hp1
    · right
      have hpos : 1 ≤ -c := by omega
      have hmul : 1 * 1 ≤ (-c) * (-c) := Int.mul_le_mul hpos hpos (by omega) (by omega)
      rw [Int.neg_mul_neg] at hmul
      have h11 : (1 : Int) * 1 = 1 := rfl
      rw [h11] at hmul
      exact hmul
    · left; rfl
    · right
      have hmul : 1 * 1 ≤ c * c := Int.mul_le_mul hp1 hp1 (by omega) (by omega)
      have h11 : (1 : Int) * 1 = 1 := rfl
      rw [h11] at hmul
      exact hmul
  rcases h1_or_0 with rfl | hcsq
  · simp at h
  · have h3 : 1 * 3 ≤ c * c * (r + 1) :=
      Int.mul_le_mul hcsq (by omega : (3 : Int) ≤ r + 1) (by omega) (by omega)
    omega
