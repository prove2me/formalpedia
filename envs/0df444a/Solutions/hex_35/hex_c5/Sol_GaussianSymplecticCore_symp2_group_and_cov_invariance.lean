-- Prove2me | solution 1 for GaussianSymplecticCore.symp2_group_and_cov_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:34:57.450923+00:00
-- url     : https://prove2.me/submissions/779cfa50-617f-44b6-b16d-117a01adc487

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP
import Theorems.hex_84.hex_e4.Thm_GaussianSymplecticCore_matDet_mul
import Theorems.hex_4c.hex_82.Thm_GaussianSymplecticCore_matDet_trans
import Theorems.hex_b3.hex_83.Thm_GaussianSymplecticCore_symp2_iff_det_one

open GaussianSymplecticCore

theorem solution (S1 S2 V : Mat2)
    (h1 : IsSymp2 S1) (h2 : IsSymp2 S2) :
    IsSymp2 (matMul S1 S2) ∧
    matDet (matMul (matMul S1 V) (matTrans S1)) = matDet V := by
  have hd1 : matDet S1 = 1 := (symp2_iff_det_one S1).mp h1
  have hd2 : matDet S2 = 1 := (symp2_iff_det_one S2).mp h2
  constructor
  · apply (symp2_iff_det_one (matMul S1 S2)).mpr
    rw [matDet_mul, hd1, hd2]; rfl
  · rw [matDet_mul, matDet_mul, matDet_trans, hd1]
    simp only [Int.one_mul, Int.mul_one]
