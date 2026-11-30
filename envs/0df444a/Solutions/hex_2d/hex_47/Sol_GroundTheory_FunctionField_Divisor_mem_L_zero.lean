-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.mem_L_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:51:27.613555+00:00
-- url     : https://prove2.me/submissions/405ea430-84bb-40fe-9888-875613fcb2d5

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_ac.hex_1e.Thm_GroundTheory_FunctionField_Divisor_mem_L
import Theorems.hex_25.hex_c7.Thm_GroundTheory_FunctionField_Place_isAlgebraic_iff_forall_mem
import Theorems.hex_fa.hex_38.Thm_GroundTheory_FunctionField_Place_valuation_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution {z : K} : z ∈ L (0 : Divisor k K) ↔ IsAlgebraic k z := by
  rw [Place.isAlgebraic_iff_forall_mem, mem_L]
  refine forall_congr' fun v => ?_
  rw [Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero, v.valuation_le_one_iff]
end GroundTheory.FunctionField.Divisor
