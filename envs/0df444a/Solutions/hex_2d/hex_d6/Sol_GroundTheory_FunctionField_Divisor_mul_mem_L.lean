-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.mul_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:11.742376+00:00
-- url     : https://prove2.me/submissions/b9d16522-7a41-40d3-acae-6bc7a05f6bc3

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_25.hex_91.Thm_GroundTheory_FunctionField_Place_valuation_eq_exp_neg_ord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution {y : K} (hy : y ≠ 0) {E : Divisor k K} {z : K} (hz : z ∈ L (E + divisor y)) :
    y * z ∈ L E := by
  intro v
  rw [map_mul, v.valuation_eq_exp_neg_ord hy]
  calc WithZero.exp (-v.ord y) * v.valuation z
      ≤ WithZero.exp (-v.ord y) * WithZero.exp ((E + divisor y : Divisor k K) v) :=
        mul_le_mul' le_rfl (hz v)
    _ = WithZero.exp (E v) := by
      rw [← WithZero.exp_add]
      congr 1
      simp only [Finsupp.coe_add, Pi.add_apply, divisor_apply]
      ring
end GroundTheory.FunctionField.Divisor
