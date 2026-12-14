-- Prove2me | solution 2 for QEC.Coding.FiberBundle.HHO20DistanceBalancing.distanceCoefficient_le_two_pow_two_hundred
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:33:38.156956+00:00
-- url     : https://prove2.me/submissions/0b27b9cd-a04f-4af5-b618-c7f5e205c533

import Mathlib
import Definitions.hex_ea.hex_c8.Def_QEC_Coding_FiberBundle_ExplicitFamily_DistanceBalancingLocality
import Definitions.hex_74.hex_1e.Def_QEC_Coding_FiberBundle_ExplicitFamily_InitialLocality
import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Definitions.hex_7e.hex_ca.Def_QEC_Coding_FiberBundle_ExplicitFamily_Asymptotics
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.HHO20DistanceBalancing
open QEC.Coding
universe u
set_option maxHeartbeats 120000
theorem solution :
    distanceCoefficient ≤ 2 ^ 200 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
