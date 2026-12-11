-- Prove2me | solution 1 for BarnardSteinerbergerSharp.d_PQ_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:50:49.038507+00:00
-- url     : https://prove2.me/submissions/3d420130-fe85-43dc-b2d1-5b83d29868dd

theorem solution (Q dQ inv_s2 t : Int) :
    (dQ - inv_s2) * Q + (Q - t * inv_s2) * dQ =
      2 * (Q * dQ) - inv_s2 * Q - t * inv_s2 * dQ := by
  simp only [Int.sub_mul]
  have h1 : dQ * Q = Q * dQ := Int.mul_comm dQ Q
  omega
