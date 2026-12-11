-- Prove2me | solution 1 for SchmidtHolonomyMatching.T33_general_rank1_bounded_degree_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:40:14.657144+00:00
-- url     : https://prove2.me/submissions/51d57f9e-ae60-4dfc-9c85-ece2f4073715

theorem solution (p q a b Delta : Int)
    (hp : 0 ≤ p) (_hq : 0 < q) (_hpq : p ≤ q) (_hb : 0 < b) (hdeg : b ≤ (Delta + 1) * a) :
    p * b + (q - p) * a ≤ (q + p * Delta) * a := by
  have h1 : p * b ≤ p * ((Delta + 1) * a) := Int.mul_le_mul_of_nonneg_left hdeg hp
  have h2 : p * ((Delta + 1) * a) + (q - p) * a = (q + p * Delta) * a := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.one_mul, Int.mul_assoc]
    omega
  omega
