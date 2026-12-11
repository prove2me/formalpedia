-- Prove2me | solution 2 for QuantumAllostery.T16_allK_ceiling_strictly_increasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:16:53.190414+00:00
-- url     : https://prove2.me/submissions/d1423a94-7171-4126-89c1-fc0435f25b7a

theorem solution (s1 s2 : Int) (h : s1 < s2) :
    2 * s1 * (s2 + 1) < 2 * s2 * (s1 + 1) := by
  simp only [Int.mul_add, Int.mul_one]
  have h1 : 2 * s1 * s2 = 2 * s2 * s1 := by ac_rfl
  rw [h1]
  omega
