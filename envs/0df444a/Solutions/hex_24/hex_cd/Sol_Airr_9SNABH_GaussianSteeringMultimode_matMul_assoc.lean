-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.matMul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:24:42.118881+00:00
-- url     : https://prove2.me/submissions/c2d574dd-cf9b-4c3c-8a55-6542ddb11307

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_d0.hex_d7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_symm
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_c6.hex_73.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_assoc
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr
import Theorems.hex_02.hex_eb.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_mul_left
import Theorems.hex_d3.hex_31.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_mul_right
import Theorems.hex_43.hex_0a.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_swap

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {m k p n : Nat} (A : MatQ m k) (B : MatQ k p) (C : MatQ p n) :
    matMul (matMul A B) C ≈ₘ matMul A (matMul B C) := by
  intro i j
  unfold matMul
  have h1 : finSum p (fun s => finSum k (fun r => A i r * B r s) * C s j)
          ≈ finSum p (fun s => finSum k (fun r => (A i r * B r s) * C s j)) :=
    finSum_congr (fun s => RatQ.equiv_symm (finSum_mul_right k (fun r => A i r * B r s) (C s j)))
  have h2 := finSum_swap p k (fun s r => (A i r * B r s) * C s j)
  have h3 : finSum k (fun r => finSum p (fun s => (A i r * B r s) * C s j))
          ≈ finSum k (fun r => finSum p (fun s => A i r * (B r s * C s j))) :=
    finSum_congr (fun r => finSum_congr (fun s => RatQ.mul_assoc (A i r) (B r s) (C s j)))
  have h4 : finSum k (fun r => finSum p (fun s => A i r * (B r s * C s j)))
          ≈ finSum k (fun r => A i r * finSum p (fun s => B r s * C s j)) :=
    finSum_congr (fun r => finSum_mul_left p (A i r) (fun s => B r s * C s j))
  exact RatQ.equiv_trans h1 (RatQ.equiv_trans h2 (RatQ.equiv_trans h3 h4))
