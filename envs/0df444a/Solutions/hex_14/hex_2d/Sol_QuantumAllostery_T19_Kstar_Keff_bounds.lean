-- Prove2me | solution 1 for QuantumAllostery.T19_Kstar_Keff_bounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:15:39.250367+00:00
-- url     : https://prove2.me/submissions/09c6f3ff-d74b-4106-8e68-f30f4a2958b4


theorem solution (K gr gp : Int) (hK : 2 ≤ K) (hgr : 0 < gr) (hgp : 0 < gp) :
    K * gr + gp < K * (gr + gp) ∧ K * (gr + gp) < K * (K * gr + gp) := by
  have h1 := Int.mul_lt_mul_of_pos_right (show (1:Int) < K by omega) hgp
  have h2 := Int.mul_lt_mul_of_pos_right (show (1:Int) < K by omega) hgr
  have h3 : gr + gp < K * gr + gp := by omega
  have h4 := Int.mul_lt_mul_of_pos_left h3 (show (0:Int) < K by omega)
  constructor <;> grind
