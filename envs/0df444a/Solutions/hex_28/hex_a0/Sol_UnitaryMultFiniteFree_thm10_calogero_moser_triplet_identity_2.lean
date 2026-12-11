-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm10_calogero_moser_triplet_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:16:04.504218+00:00
-- url     : https://prove2.me/submissions/ed38e459-fe31-4d5d-883c-045585ea4c31

theorem solution (u v w : Int) :
    (u + v) * (v + w) * (w - u)
    + (v + w) * (w + u) * (u - v)
    + (w + u) * (u + v) * (v - w)
    = -((u - v) * (v - w) * (w - u)) := by
  have expand3 (a b c : Int) :
      (a + b) * (b + c) * (c - a) =
        a * b * c + a * c * c - a * a * b - a * a * c
        + b * b * c + b * c * c - a * b * b - a * b * c := by
    have h1 : (a + b) * (b + c) = a * b + a * c + b * b + b * c := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [h1, Int.mul_sub]
    have h2 : (a * b + a * c + b * b + b * c) * c = a * b * c + a * c * c + b * b * c + b * c * c := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul]
    have h3 : (a * b + a * c + b * b + b * c) * a = a * a * b + a * a * c + a * b * b + a * b * c := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul]
      have p1 : a * b * a = a * a * b := by rw [Int.mul_comm (a * b) a, ← Int.mul_assoc]
      have p2 : a * c * a = a * a * c := by rw [Int.mul_comm (a * c) a, ← Int.mul_assoc]
      have p3 : b * b * a = a * b * b := by rw [Int.mul_comm (b * b) a, Int.mul_assoc]
      have p4 : b * c * a = a * b * c := by rw [Int.mul_comm (b * c) a, Int.mul_assoc]
      rw [p1, p2, p3, p4]
    rw [h2, h3]
    omega
  have rhs_exp : (u - v) * (v - w) * (w - u) =
      u * v * w - u * u * v - u * w * w + u * u * w
      - v * v * w + u * v * v + v * w * w - u * v * w := by
    have h1 : (u - v) * (v - w) = u * v - u * w - v * v + v * w := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [h1, Int.mul_sub]
    have h2 : (u * v - u * w - v * v + v * w) * w = u * v * w - u * w * w - v * v * w + v * w * w := by
      rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
    have h3 : (u * v - u * w - v * v + v * w) * u = u * u * v - u * u * w - u * v * v + u * v * w := by
      rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
      have q1 : u * v * u = u * u * v := by rw [Int.mul_comm (u * v) u, ← Int.mul_assoc]
      have q2 : u * w * u = u * u * w := by rw [Int.mul_comm (u * w) u, ← Int.mul_assoc]
      have q3 : v * v * u = u * v * v := by rw [Int.mul_comm (v * v) u, Int.mul_assoc]
      have q4 : v * w * u = u * v * w := by rw [Int.mul_comm (v * w) u, Int.mul_assoc]
      rw [q1, q2, q3, q4]
    rw [h2, h3]
    omega
  rw [expand3 u v w, expand3 v w u, expand3 w u v, rhs_exp]
  have c1 : v * w * u = u * v * w := by rw [Int.mul_comm (v * w) u, Int.mul_assoc]
  have c2 : w * u * v = u * v * w := by rw [Int.mul_comm (w * u) v, Int.mul_comm w u, ← Int.mul_assoc, Int.mul_comm v u]
  have c3 : v * u * u = u * u * v := by rw [Int.mul_comm (v * u) u, Int.mul_comm v u, ← Int.mul_assoc]
  have c4 : v * v * u = u * v * v := by rw [Int.mul_comm (v * v) u, Int.mul_assoc]
  have c5 : w * u * u = u * u * w := by rw [Int.mul_comm (w * u) u, Int.mul_comm w u, ← Int.mul_assoc]
  have c6 : w * w * u = u * w * w := by rw [Int.mul_comm (w * w) u, Int.mul_assoc]
  have c7 : w * v * v = v * v * w := by rw [Int.mul_comm (w * v) v, Int.mul_comm w v, ← Int.mul_assoc]
  have c8 : w * w * v = v * w * w := by rw [Int.mul_comm (w * w) v, Int.mul_assoc]
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  omega
