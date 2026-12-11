-- Prove2me | solution 1 for SchmidtHolonomyMatching.T40_hetero_general_aligned_approx
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:41:44.709415+00:00
-- url     : https://prove2.me/submissions/1c39a855-cc7a-47a7-8d0c-64ec628de830

theorem solution (kmin kmax q W nu E1 E2 : Int)
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hq : kmax ≤ q)
    (_hW : 0 ≤ W) (_hnu : 0 ≤ nu) (hE1 : kmin * W ≤ q * E1) (hE2 : nu ≤ E2) :
    kmin * (kmax * W + (q - kmax) * nu) ≤ (kmax * q + kmin * (q - kmax)) * E1 ∨
    kmin * (kmax * W + (q - kmax) * nu) ≤ (kmax * q + kmin * (q - kmax)) * E2 := by
  have h1 : kmax * (kmin * W) ≤ kmax * (q * E1) := Int.mul_le_mul_of_nonneg_left hE1 (by omega)
  have h2 : kmin * (q - kmax) * nu ≤ kmin * (q - kmax) * E2 :=
    Int.mul_le_mul_of_nonneg_left hE2 (Int.mul_nonneg (by omega) (by omega))
  have hcomb : kmin * (kmax * W + (q - kmax) * nu) ≤ kmax * q * E1 + kmin * (q - kmax) * E2 := by
    have hsw : kmin * (kmax * W) = kmax * (kmin * W) := Int.mul_left_comm kmin kmax W
    have hmul : kmin * (kmax * W + (q - kmax) * nu) = kmin * (kmax * W) + kmin * (q - kmax) * nu := by
      simp only [Int.mul_add, Int.mul_assoc]
    have hmul2 : kmax * (q * E1) = kmax * q * E1 := by rw [Int.mul_assoc]
    omega
  rcases Int.le_total E2 E1 with h | h
  · left
    have hd : kmin * (q - kmax) * E2 ≤ kmin * (q - kmax) * E1 :=
      Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg (by omega) (by omega))
    have hexp : (kmax * q + kmin * (q - kmax)) * E1 = kmax * q * E1 + kmin * (q - kmax) * E1 := by
      rw [Int.add_mul]
    omega
  · right
    have hd : kmax * q * E1 ≤ kmax * q * E2 :=
      Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg (by omega) (by omega))
    have hexp : (kmax * q + kmin * (q - kmax)) * E2 = kmax * q * E2 + kmin * (q - kmax) * E2 := by
      rw [Int.add_mul]
    omega
