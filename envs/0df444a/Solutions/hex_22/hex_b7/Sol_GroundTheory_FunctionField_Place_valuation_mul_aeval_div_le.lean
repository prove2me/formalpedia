-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.valuation_mul_aeval_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:20.618349+00:00
-- url     : https://prove2.me/submissions/2d043204-8391-4db4-89b2-956210d2a6f3

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_cd.hex_3d.Thm_P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819
import Theorems.hex_38.hex_f7.Thm_GroundTheory_FunctionField_Place_valuation_aeval_eq_one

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
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) {x : K} (hx : v.valuation x < 1)
    (r : k[X]) {s : k[X]} (hs : s.coeff 0 ≠ 0) :
    v.valuation (x * (aeval x r / aeval x s)) ≤ v.valuation x := by
  rw [map_mul, map_div₀, v.valuation_aeval_eq_one hx hs, div_one]
  exact mul_le_of_le_one_right' (v.valuation_aeval_le_one' hx.le r)
end GroundTheory.FunctionField.Place
