-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_bd_ten_d2_eps0_no_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:22:31.727282+00:00
-- url     : https://prove2.me/submissions/fdac958c-c1e8-4792-bca4-cf75f2beb0ab

theorem solution (a m : Nat) (hm : 2 ≤ m) :
    8 * a * (m - 1) ≠ 12 * (m - 1) ∧ 16 * a * (m - 1) ≠ 24 * (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hm1 : 2 + r - 1 = r + 1 := by omega
  rw [hm1]
  constructor
  · intro h
    have h2 : 8 * a * (r + 1) = (2 * a) * (4 * (r + 1)) := by
      calc 8 * a * (r + 1) = ((2 * 4) * a) * (r + 1) := rfl
        _ = ((2 * a) * 4) * (r + 1) := by rw [Nat.mul_right_comm 2 4 a]
        _ = (2 * a) * (4 * (r + 1)) := Nat.mul_assoc (2 * a) 4 (r + 1)
    have h3 : 12 * (r + 1) = 3 * (4 * (r + 1)) := by omega
    rw [h2, h3] at h
    have h4 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * (r + 1)) h
    omega
  · intro h
    have h2 : 16 * a * (r + 1) = (2 * a) * (8 * (r + 1)) := by
      calc 16 * a * (r + 1) = ((2 * 8) * a) * (r + 1) := rfl
        _ = ((2 * a) * 8) * (r + 1) := by rw [Nat.mul_right_comm 2 8 a]
        _ = (2 * a) * (8 * (r + 1)) := Nat.mul_assoc (2 * a) 8 (r + 1)
    have h3 : 24 * (r + 1) = 3 * (8 * (r + 1)) := by omega
    rw [h2, h3] at h
    have h4 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 8 * (r + 1)) h
    omega
