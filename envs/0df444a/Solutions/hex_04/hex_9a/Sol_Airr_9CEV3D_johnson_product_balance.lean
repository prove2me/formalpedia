-- Prove2me | solution 1 for Airr_9CEV3D.johnson_product_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:54:53.280054+00:00
-- url     : https://prove2.me/submissions/a91c42a7-4f75-4449-9836-9949a208e24c

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_61.hex_19.Thm_Airr_9CEV3D_johnson_n_tr_eq_k_nk_N
import Theorems.hex_46.hex_fc.Thm_Airr_9CEV3D_johnson_tauL_eq_n_theta1

open Airr_9CEV3D

theorem solution (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k * (n - k) * johnsonAbsTheta1 n k * binom n k =
      johnsonTrans n k * (johnsonTrans n k + johnsonAbsTheta1 n k) := by
  rw [johnson_tauL_eq_n_theta1 n k hk hkn]
  have h1 := johnson_n_tr_eq_k_nk_N n k hk hkn
  calc
    k * (n - k) * johnsonAbsTheta1 n k * binom n k
      = (k * (n - k) * binom n k) * johnsonAbsTheta1 n k := by
          rw [Nat.mul_assoc (k * (n - k)), Nat.mul_comm (johnsonAbsTheta1 n k) (binom n k),
              ← Nat.mul_assoc]
    _ = (n * johnsonTrans n k) * johnsonAbsTheta1 n k := by rw [h1]
    _ = johnsonTrans n k * (n * johnsonAbsTheta1 n k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm n (johnsonTrans n k), Nat.mul_assoc]
