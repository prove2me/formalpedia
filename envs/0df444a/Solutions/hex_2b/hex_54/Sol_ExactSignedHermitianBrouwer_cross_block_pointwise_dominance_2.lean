-- Prove2me | solution 2 for ExactSignedHermitianBrouwer.cross_block_pointwise_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:05:28.665758+00:00
-- url     : https://prove2.me/submissions/885a56af-a586-4856-aefb-b66f55ca2195

theorem solution (D q p x : Int)
    (hD : 0 < D) (hq0 : 0 < q) (hq : 2 * q <= D) (hp0 : 0 <= p) (hp : 4 * p <= D) :
    D * q * (max (p - q + 2 * x) 0 - max (p - q) 0 - min q p) + 2 * q * q * p <=
      2 * D * (x * x) := by
  have hsq : 0 <= (2 * x - q) * (2 * x - q) := by
    by_cases h : 0 <= 2 * x - q
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hsq_exp : (2 * x - q) * (2 * x - q) = 4 * (x * x) - 4 * (q * x) + q * q := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
      calc 2 * x * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
        _ = 2 * ((2 * x) * x) := by rw [Int.mul_comm x (2 * x)]
        _ = 2 * (2 * (x * x)) := by rw [Int.mul_assoc 2 x x]
        _ = 4 * (x * x) := by omega
    have h2 : 2 * x * q = 2 * (q * x) := by rw [Int.mul_assoc, Int.mul_comm x q]
    have h3 : q * (2 * x) = 2 * (q * x) := by rw [Int.mul_comm q (2 * x), h2]
    omega
  have hDq_core : D * q * (2 * x - q) + 2 * q * q * p <= 2 * D * (x * x) := by
    have hq2 : 0 <= q * q := Int.mul_nonneg (by omega) (by omega)
    have h4pq : 4 * (q * q * p) <= D * (q * q) := by
      have h := Int.mul_le_mul_of_nonneg_left hp hq2
      have hl : q * q * (4 * p) = 4 * (q * q * p) := by
        calc q * q * (4 * p) = (4 * p) * (q * q) := Int.mul_comm (q * q) (4 * p)
          _ = 4 * (p * (q * q)) := Int.mul_assoc 4 p (q * q)
          _ = 4 * (q * q * p) := by rw [Int.mul_comm p (q * q)]
      have hr : q * q * D = D * (q * q) := Int.mul_comm (q * q) D
      omega
    have hDsq : 0 <= D * (4 * (x * x) - 4 * (q * x) + q * q) :=
      Int.mul_nonneg (by omega) (by omega)
    have hDmul : D * (4 * (x * x) - 4 * (q * x) + q * q) =
        4 * (D * (x * x)) - 4 * (D * (q * x)) + D * (q * q) := by
      rw [Int.mul_add, Int.mul_sub]
      have ha : D * (4 * (x * x)) = 4 * (D * (x * x)) := by
        rw [← Int.mul_assoc, Int.mul_comm D 4, Int.mul_assoc]
      have hb : D * (4 * (q * x)) = 4 * (D * (q * x)) := by
        rw [← Int.mul_assoc, Int.mul_comm D 4, Int.mul_assoc]
      omega
    have hlhs : 2 * (D * q * (2 * x - q) + 2 * q * q * p) =
        4 * (D * (q * x)) - 2 * (D * (q * q)) + 4 * (q * q * p) := by
      rw [Int.mul_add, Int.mul_sub]
      have ha : 2 * (D * q * (2 * x)) = 4 * (D * (q * x)) := by
        calc 2 * (D * q * (2 * x)) = 2 * ((2 * x) * (D * q)) := by rw [Int.mul_comm (D * q) (2 * x)]
          _ = 2 * (2 * (x * (D * q))) := by rw [Int.mul_assoc 2 x (D * q)]
          _ = 4 * (x * (D * q)) := by omega
          _ = 4 * (D * q * x) := by rw [Int.mul_comm x (D * q)]
          _ = 4 * (D * (q * x)) := by rw [Int.mul_assoc D q x]
      have hb : 2 * (D * q * q) = 2 * (D * (q * q)) := by rw [Int.mul_assoc D q q]
      have hc : 2 * (2 * q * q * p) = 4 * (q * q * p) := by
        calc 2 * (2 * q * q * p) = 2 * (2 * (q * q * p)) := by
              rw [Int.mul_assoc 2 q q, Int.mul_assoc 2 (q * q) p]
          _ = 4 * (q * q * p) := by omega
      have hd : 2 * (D * q * (2 * x) - D * q * q) = 2 * (D * q * (2 * x)) - 2 * (D * q * q) :=
        Int.mul_sub 2 _ _
      omega
    have hrhs : 2 * (2 * D * (x * x)) = 4 * (D * (x * x)) := by
      have hm : 2 * D * (x * x) = 2 * (D * (x * x)) := Int.mul_assoc 2 D (x * x)
      omega
    omega
  have hneg_branch : D * q * (-p) + 2 * q * q * p <= 2 * D * (x * x) := by
    have h := Int.mul_le_mul_of_nonneg_right hq hp0
    have hq' := Int.mul_le_mul_of_nonneg_right h (by omega : 0 <= q)
    have ha : 2 * q * p * q = 2 * q * q * p := by
      calc 2 * q * p * q = 2 * q * (p * q) := Int.mul_assoc (2 * q) p q
        _ = 2 * q * (q * p) := by rw [Int.mul_comm p q]
        _ = 2 * q * q * p := by rw [← Int.mul_assoc]
    have hb : D * p * q = D * q * p := by
      rw [Int.mul_assoc, Int.mul_comm p q, ← Int.mul_assoc]
    have hc : D * q * (-p) = -(D * q * p) := Int.mul_neg (D * q) p
    have hx2 : 0 <= 2 * D * (x * x) := by
      have hxx : 0 <= x * x := by
        by_cases hxn : 0 <= x
        · exact Int.mul_nonneg hxn hxn
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact Int.mul_nonneg (by omega) hxx
    omega
  by_cases hqp : q <= p
  · have h2 : max (p - q) 0 = p - q := Int.max_eq_left (by omega)
    have h3 : min q p = q := Int.min_eq_left hqp
    by_cases hx : 0 <= p - q + 2 * x
    · have h4 : max (p - q + 2 * x) 0 = p - q + 2 * x := Int.max_eq_left hx
      rw [h2, h3, h4]
      have h5 : p - q + 2 * x - (p - q) - q = 2 * x - q := by omega
      rw [h5]
      exact hDq_core
    · have h4 : max (p - q + 2 * x) 0 = 0 := Int.max_eq_right (by omega)
      rw [h2, h3, h4]
      have h5 : 0 - (p - q) - q = -p := by omega
      rw [h5]
      exact hneg_branch
  · have h2 : max (p - q) 0 = 0 := Int.max_eq_right (by omega)
    have h3 : min q p = p := Int.min_eq_right (by omega)
    by_cases hx : 0 <= p - q + 2 * x
    · have h4 : max (p - q + 2 * x) 0 = p - q + 2 * x := Int.max_eq_left hx
      rw [h2, h3, h4]
      have h5 : p - q + 2 * x - 0 - p = 2 * x - q := by omega
      rw [h5]
      exact hDq_core
    · have h4 : max (p - q + 2 * x) 0 = 0 := Int.max_eq_right (by omega)
      rw [h2, h3, h4]
      have h5 : 0 - 0 - p = -p := by omega
      rw [h5]
      exact hneg_branch
