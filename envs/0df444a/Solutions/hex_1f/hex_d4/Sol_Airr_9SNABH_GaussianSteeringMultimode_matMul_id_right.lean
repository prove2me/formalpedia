-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.matMul_id_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:25:16.302426+00:00
-- url     : https://prove2.me/submissions/fda6f599-e33c-40cf-9024-51eaad3be85d

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_4a.hex_61.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_one
import Theorems.hex_1f.hex_a1.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_zero
import Theorems.hex_c0.hex_af.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_congr
import Theorems.hex_94.hex_2e.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_delta_right

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {m n : Nat} (A : MatQ m n) : matMul A (matId n) ≈ₘ A := by
  intro i j
  unfold matMul matId
  have hc : ∀ r : Fin n, A i r * (if r = j then (1 : RatQ) else 0)
          ≈ (if r = j then A i r else 0) := by
    intro r
    by_cases h : r = j
    · subst h; simp [RatQ.mul_one]
    · simp [h, RatQ.mul_zero]
  exact RatQ.equiv_trans (finSum_congr hc) (finSum_delta_right j (fun r => A i r))
