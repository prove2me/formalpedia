-- Prove2me | solution 1 for HarmonicFrameUncertainty.babel_welch_defect_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:45:27.283852+00:00
-- url     : https://prove2.me/submissions/b8d42812-6c0b-452e-bcd6-ec09659b419a

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (d M k offSq sumAll mu mu1k deltaTF : Int)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hmu : 0 ≤ mu)
    (hFP : d * offSq = M * (M - d) + d * deltaTF)
    (hL1L2 : offSq ≤ mu * sumAll)
    (hTopK : k * sumAll ≤ M * (M - 1) * mu1k) :
    k * (M * (M - d) + d * deltaTF) ≤ d * (M * (M - 1) * (mu * mu1k)) := by
  have h1 : k * (d * offSq) ≤ k * (d * (mu * sumAll)) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hL1L2 hd) hk
  have h2 : d * (mu * (k * sumAll)) ≤ d * (mu * (M * (M - 1) * mu1k)) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hTopK hmu) hd
  have e1 : k * (d * (mu * sumAll)) = d * (mu * (k * sumAll)) := by
    calc
      k * (d * (mu * sumAll)) = d * (k * (mu * sumAll)) := by
        rw [← Int.mul_assoc, Int.mul_comm k d, Int.mul_assoc]
      _ = d * (mu * (k * sumAll)) := by
        rw [← Int.mul_assoc k mu sumAll, Int.mul_comm k mu, Int.mul_assoc]
  have e2 : d * (mu * (M * (M - 1) * mu1k)) = d * (M * (M - 1) * (mu * mu1k)) := by
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm mu (M * (M - 1)), Int.mul_assoc]
  rw [hFP] at h1
  rw [e1] at h1
  rw [e2] at h2
  exact Int.le_trans h1 h2
