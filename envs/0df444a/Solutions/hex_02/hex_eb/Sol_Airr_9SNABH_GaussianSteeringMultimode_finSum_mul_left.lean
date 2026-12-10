-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:23:11.644965+00:00
-- url     : https://prove2.me/submissions/d71810e8-2202-40c7-abb2-8b1b59269c79

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_d0.hex_d7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_symm
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_c6.hex_d9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_add
import Theorems.hex_1f.hex_a1.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_zero

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ (n : Nat) (c : RatQ) (f : Fin n → RatQ),
    finSum n (fun i => c * f i) ≈ c * finSum n f
  | 0, c, _ => RatQ.equiv_symm (RatQ.mul_zero c)
  | n + 1, c, f => by
      simp only [finSum]
      exact RatQ.equiv_trans
        (RatQ.add_congr (solution n c (fun i => f i.castSucc)) (RatQ.equiv_refl _))
        (RatQ.equiv_symm (RatQ.mul_add c _ _))
