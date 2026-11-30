-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.valuation_aeval_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:33.797362+00:00
-- url     : https://prove2.me/submissions/c64f61d8-76ff-45b6-91a7-99e8b808dc81

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_b3.hex_66.Thm_GroundTheory_FunctionField_Place_valuation_aeval_sub_coeff_zero_le
import Theorems.hex_98.hex_95.Thm_P2M_GroundTheory_FunctionField_Place_valuation_algebraMap__1215bcdcaa8c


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
theorem _root_.solution (v : Place k K) {x : K} (hx : v.valuation x < 1) {s : k[X]}
    (hs : s.coeff 0 ≠ 0) : v.valuation (aeval x s) = 1 := by
  have h1 := v.valuation_algebraMap' hs
  have hlt : v.valuation (aeval x s - algebraMap k K (s.coeff 0)) <
      v.valuation (algebraMap k K (s.coeff 0)) := by
    rw [h1]; exact lt_of_le_of_lt (v.valuation_aeval_sub_coeff_zero_le hx.le s) hx
  have : aeval x s = algebraMap k K (s.coeff 0) + (aeval x s - algebraMap k K (s.coeff 0)) := by
    ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt, h1]
end GroundTheory.FunctionField.Place
