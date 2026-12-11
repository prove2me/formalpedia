-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.star_clique_minst_exact_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:53:58.911325+00:00
-- url     : https://prove2.me/submissions/1f296c4c-2116-4669-bd10-e5aa89d1c969

theorem solution (m a b : Int)
    (hm : 0 <= m) (ha : 0 <= a) (hba : b <= a) :
    (m * b + 2 * a) * (m * b + 2 * a) <= m * m * (b * b) + 4 * (m + 1) * (a * a) := by
  have hdiff : 0 <= 4 * m * a * (a - b) := by
    have h1 : 0 <= 4 * m := by omega
    have h2 : 0 <= 4 * m * a := Int.mul_nonneg h1 ha
    exact Int.mul_nonneg h2 (by omega)
  have hlhs : (m * b + 2 * a) * (m * b + 2 * a) =
      m * m * (b * b) + 4 * (m * (a * b)) + 4 * (a * a) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 : m * b * (m * b) = m * m * (b * b) := by
      calc m * b * (m * b) = m * (b * (m * b)) := Int.mul_assoc m b (m * b)
        _ = m * ((m * b) * b) := by rw [Int.mul_comm b (m * b)]
        _ = m * (m * (b * b)) := by rw [Int.mul_assoc m b b]
        _ = m * m * (b * b) := (Int.mul_assoc m m (b * b)).symm
    have c2 : m * b * (2 * a) = 2 * (m * (a * b)) := by
      calc m * b * (2 * a) = 2 * (m * b * a) := by
            rw [Int.mul_comm (m * b) (2 * a), Int.mul_assoc 2 a (m * b), Int.mul_comm a (m * b)]
        _ = 2 * (m * (b * a)) := by rw [Int.mul_assoc m b a]
        _ = 2 * (m * (a * b)) := by rw [Int.mul_comm b a]
    have c3 : 2 * a * (m * b) = 2 * (m * (a * b)) := by rw [Int.mul_comm (2 * a) (m * b), c2]
    have c4 : 2 * a * (2 * a) = 4 * (a * a) := by
      calc 2 * a * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a (2 * a)
        _ = 2 * ((2 * a) * a) := by rw [Int.mul_comm a (2 * a)]
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
        _ = 4 * (a * a) := by omega
    omega
  have hrhs : 4 * (m + 1) * (a * a) = 4 * (m * (a * a)) + 4 * (a * a) := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_assoc 4 m (a * a)]
  have hexp : 4 * m * a * (a - b) = 4 * (m * (a * a)) - 4 * (m * (a * b)) := by
    rw [Int.mul_sub]
    have ca : 4 * m * a * a = 4 * (m * (a * a)) := by
      rw [Int.mul_assoc (4 * m) a a, Int.mul_assoc 4 m (a * a)]
    have cb : 4 * m * a * b = 4 * (m * (a * b)) := by
      rw [Int.mul_assoc (4 * m) a b, Int.mul_assoc 4 m (a * b)]
    omega
  omega
