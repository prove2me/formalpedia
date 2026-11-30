-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:16.013546+00:00
-- url     : https://prove2.me/submissions/b58c17e4-8a18-41f7-a3ec-96bb2d92881b

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Theorems.hex_d0.hex_f0.Thm_GroundTheory_FunctionField_Place_exists_approx_const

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
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (S : Finset (Place k K)) (y : Place k K → K) (n : Place k K → ℤ) :
    ∃ z : K, ∀ v ∈ S, v.valuation (z - y v) ≤ WithZero.exp (-n v) := by
  set N : ℤ := ∑ v ∈ S, ((n v).natAbs : ℤ) with hN
  obtain ⟨z, hz⟩ := exists_approx_const S y N
  refine ⟨z, fun v hv => (hz v hv).trans ?_⟩
  rw [WithZero.exp_le_exp, neg_le_neg_iff]
  have := Finset.single_le_sum (f := fun v : Place k K => ((n v).natAbs : ℤ))
    (fun _ _ => Int.natCast_nonneg _) hv
  omega
end GroundTheory.FunctionField.Place
