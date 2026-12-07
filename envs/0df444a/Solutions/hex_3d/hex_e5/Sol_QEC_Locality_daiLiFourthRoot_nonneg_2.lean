-- Prove2me | solution 2 for QEC.Locality.daiLiFourthRoot_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:45.273602+00:00
-- url     : https://prove2.me/submissions/5acabfaf-43e0-4c1e-a065-b43a282e5a0d

import Definitions.hex_43.hex_a7.Def_QEC_Locality_OptimalTradeoff_CorrectablePartition
import Definitions.hex_c7.hex_20.Def_QEC_Locality_OptimalTradeoff_CountComposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ]
theorem solution (x : ℝ) :
    0 ≤ daiLiFourthRoot x := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
