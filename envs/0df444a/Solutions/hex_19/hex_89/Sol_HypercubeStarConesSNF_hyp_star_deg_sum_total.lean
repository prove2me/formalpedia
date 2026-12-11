-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_deg_sum_total
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:19:26.546731+00:00
-- url     : https://prove2.me/submissions/b2987789-970b-411b-adf7-9b64918bbc8d

theorem solution (d m : Nat) :
    (2 ^ d * (d + m) + (2 ^ d * m) * (d + 1) = 2 ^ d * (d * (m + 1) + 2 * m)) ∧
    (2 ^ d * (d * m) + (2 ^ d * m) * d = 2 ^ d * (2 * d * m)) ∧
    (2 ^ d * (d + m + d * m) + (2 ^ d * m) * (2 * d + 1) = 2 ^ d * ((3 * d + 2) * m + d)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 ^ d * m) * (d + 1) = 2 ^ d * (m * d + m) := by
      rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    rw [h1, ← Nat.mul_add]
    congr 1
    rw [Nat.mul_add d m 1, Nat.mul_one, Nat.mul_comm d m]
    omega
  · have h1 : (2 ^ d * m) * d = 2 ^ d * (m * d) := Nat.mul_assoc _ _ _
    rw [h1, ← Nat.mul_add]
    congr 1
    rw [Nat.mul_comm m d, Nat.mul_assoc 2 d m]
    omega
  · have h1 : (2 ^ d * m) * (2 * d + 1) = 2 ^ d * (m * (2 * d + 1)) := Nat.mul_assoc _ _ _
    rw [h1, ← Nat.mul_add]
    congr 1
    rw [Nat.mul_add m (2 * d) 1, Nat.mul_one, Nat.mul_left_comm m 2 d, Nat.mul_comm m d, Nat.add_mul (3 * d) 2 m, Nat.mul_assoc 3 d m]
    omega
