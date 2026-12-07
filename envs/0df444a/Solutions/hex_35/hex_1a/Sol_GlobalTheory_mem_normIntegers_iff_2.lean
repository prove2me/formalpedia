-- Prove2me | solution 2 for GlobalTheory.mem_normIntegers_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:00.806485+00:00
-- url     : https://prove2.me/submissions/a3a5fb89-1360-4e5f-9245-95bcc532b1fe

import Mathlib
import Definitions.hex_85.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_PowLeComapMapPow
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
universe u
theorem solution {C : Type*} [NormedField C] [IsUltrametricDist C] {x : C} :
    x ∈ normIntegers C ↔ ‖x‖ ≤ 1 := by 
  exact Iff.rfl
