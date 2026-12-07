-- Prove2me | solution 2 for QEC.Distillation.TwoQubit.zzOddWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:20.496132+00:00
-- url     : https://prove2.me/submissions/2a7e5813-875e-4f86-ba53-241693c6abd8

import Definitions.hex_2c.hex_32.Def_QEC_Distillation_TwoQubitOperations_Parity
import Definitions.hex_94.hex_f3.Def_QEC_Distillation_TwoQubitOperations_ParityWeights
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.TwoQubit
open scoped InnerProductSpace
theorem solution (psi : TwoQubitSpace) :
    0 ≤ zzOddWeight psi := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
