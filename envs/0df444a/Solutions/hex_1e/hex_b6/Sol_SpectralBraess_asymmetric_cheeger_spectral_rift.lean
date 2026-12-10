-- Prove2me | solution 1 for SpectralBraess.asymmetric_cheeger_spectral_rift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:05:39.633012+00:00
-- url     : https://prove2.me/submissions/06a05f0d-8f5c-498f-97ad-f622e5dd7842

theorem solution (r s : Int) (hr : 1 ≤ r) (hrs : r < s) :
    -- (1) (sqrt(rs) + 1)^2 < (r+1)*(s+1) <=> 4*r*s < (r + s)^2
    (4 * (r * s) < (r + s) * (r + s)) ∧
    -- (2) Psi(r, s; 1) < Cheeger floor (r+s)/(r+s+2) <=> 4*(r+1)*(s+1) < (r + s + 2)^2
    (4 * ((r + 1) * (s + 1)) < (r + s + 2) * (r + s + 2)) := by
  have hpos : 0 < (s - r) * (s - r) := Int.mul_pos (by omega) (by omega)
  have id1 : (r + s) * (r + s) - 4 * (r * s) = (s - r) * (s - r) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm s r]; omega
  have id2 : (r + s + 2) * (r + s + 2) - 4 * ((r + 1) * (s + 1)) = (s - r) * (s - r) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm s r]; omega
  have _ := hr
  omega
