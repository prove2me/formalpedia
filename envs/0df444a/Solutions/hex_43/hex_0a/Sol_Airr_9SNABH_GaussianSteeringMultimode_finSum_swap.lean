-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.finSum_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:23:51.058779+00:00
-- url     : https://prove2.me/submissions/e3c2ee99-56d1-464a-9812-336d51bf7a1e

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
import Theorems.hex_41.hex_f9.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_add_congr
import Theorems.hex_60.hex_77.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_refl
import Theorems.hex_d0.hex_d7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_symm
import Theorems.hex_1b.hex_e7.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_equiv_trans
import Theorems.hex_ad.hex_96.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_add
import Theorems.hex_81.hex_0c.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_zero

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution : ∀ (m n : Nat) (f : Fin m → Fin n → RatQ),
    finSum m (fun i => finSum n (fun j => f i j)) ≈ finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => RatQ.equiv_symm (finSum_zero n)
  | m + 1, n, f => by
      simp only [finSum]
      have ih := solution m n (fun i j => f i.castSucc j)
      have h1 := RatQ.add_congr ih (RatQ.equiv_refl (finSum n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)))
      exact RatQ.equiv_trans h1 (RatQ.equiv_symm (finSum_add n _ _))
