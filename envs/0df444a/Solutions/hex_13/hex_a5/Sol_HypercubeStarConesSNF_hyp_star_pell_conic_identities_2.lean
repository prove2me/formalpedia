-- Prove2me | solution 2 for HypercubeStarConesSNF.hyp_star_pell_conic_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:24:57.764345+00:00
-- url     : https://prove2.me/submissions/f871a3e8-8cfd-4231-8bae-6ab1896322d2

theorem solution (m k : Nat) :
    (4 + 5 * k * k = (m + 4) * (m + 4) → 5 * (m + 2) * (m + 6) = (5 * k) * (5 * k)) ∧
    (4 + 15 * k * k = (m + 4) * (m + 4) → 15 * (m + 2) * (m + 6) = (15 * k) * (15 * k)) := by
  have hm : (m + 2) * (m + 6) + 4 = (m + 4) * (m + 4) := by
    rw [Nat.add_mul m 2 (m + 6), Nat.mul_add m m 6, Nat.mul_add 2 m 6]
    rw [Nat.add_mul m 4 (m + 4), Nat.mul_add m m 4, Nat.mul_add 4 m 4]
    omega
  constructor
  · intro h5
    have hsq : (5 * k) * (5 * k) = 5 * (5 * k * k) := by
      calc (5 * k) * (5 * k) = 5 * (k * (5 * k)) := Nat.mul_assoc 5 k (5 * k)
        _ = 5 * (5 * (k * k)) := by rw [Nat.mul_left_comm k 5 k]
        _ = 5 * (5 * k * k) := by rw [← Nat.mul_assoc 5 k k]
    rw [hsq, Nat.mul_assoc 5 (m + 2) (m + 6)]
    congr 1
    omega
  · intro h15
    have hsq : (15 * k) * (15 * k) = 15 * (15 * k * k) := by
      calc (15 * k) * (15 * k) = 15 * (k * (15 * k)) := Nat.mul_assoc 15 k (15 * k)
        _ = 15 * (15 * (k * k)) := by rw [Nat.mul_left_comm k 15 k]
        _ = 15 * (15 * k * k) := by rw [← Nat.mul_assoc 15 k k]
    rw [hsq, Nat.mul_assoc 15 (m + 2) (m + 6)]
    congr 1
    omega
