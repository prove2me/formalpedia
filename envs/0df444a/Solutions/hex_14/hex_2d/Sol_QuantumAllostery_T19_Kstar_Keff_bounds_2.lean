-- Prove2me | solution 2 for QuantumAllostery.T19_Kstar_Keff_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:17:37.901218+00:00
-- url     : https://prove2.me/submissions/d29d7043-54ed-42cf-95d5-0092d21620ae

import Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int

open QuantumAllostery

theorem solution (K gr gp : Int) (hK : 2 ≤ K) (hgr : 0 < gr) (hgp : 0 < gp) :
    K * gr + gp < K * (gr + gp) ∧ K * (gr + gp) < K * (K * gr + gp) := by
  have h1 : 0 < (K - 1) * gp := mul_pos_int (by omega) hgp
  have h2 : 0 < (K - 1) * (K * gr) := mul_pos_int (by omega) (mul_pos_int (by omega) hgr)
  refine ⟨?_, ?_⟩
  · have heq : K * (gr + gp) - (K * gr + gp) = (K - 1) * gp := by
      simp only [Int.mul_add, Int.sub_mul, Int.one_mul]; omega
    omega
  · have heq : K * (K * gr + gp) - K * (gr + gp) = (K - 1) * (K * gr) := by
      simp only [Int.mul_add, Int.sub_mul, Int.one_mul]
      have a : K * (K * gr) = K * (K * gr) := rfl
      have b : K * (K * gr) = K * gr * K := by ac_rfl
      omega
    omega
