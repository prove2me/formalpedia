-- Prove2me | solution 1 for GroundTheory.FunctionField.finrank_L_zero_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:29.329365+00:00
-- url     : https://prove2.me/submissions/2b103b97-4fac-44d7-941a-6a3b8ac52a60

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Theorems.hex_49.hex_5f.Thm_GroundTheory_FunctionField_Divisor_finrank_L_zero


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
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
namespace GroundTheory.FunctionField
theorem _root_.solution (hk : algebraicClosure k K = ⊥) :
    finrank k (L (0 : Divisor k K)) = 1 := by
  rw [finrank_L_zero, hk, IntermediateField.finrank_bot]
end GroundTheory.FunctionField
