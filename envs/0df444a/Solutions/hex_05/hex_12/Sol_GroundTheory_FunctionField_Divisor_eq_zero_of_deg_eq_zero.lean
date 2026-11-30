-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.eq_zero_of_deg_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:38:26.537679+00:00
-- url     : https://prove2.me/submissions/da6a5504-cecf-49d4-8872-02e87e1d8b8c

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_e5.hex_8a.Thm_GroundTheory_FunctionField_Place_deg_pos
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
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
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
open GroundTheory.FunctionField.Divisor
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution {D : Divisor k K} (hD : 0 ≤ D) (h : deg D = 0) : D = 0 := by
  rw [deg_eq_sum] at h
  have hnn : ∀ v ∈ D.support, 0 ≤ D v * v.deg := fun v _ =>
    mul_nonneg (by simpa using Finsupp.le_def.1 hD v) (Int.natCast_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  ext v
  by_cases hv : v ∈ D.support
  · have := h0 v hv
    have hdeg : (0 : ℤ) < v.deg := by exact_mod_cast v.deg_pos
    rcases mul_eq_zero.1 this with h' | h'
    · simpa using h'
    · omega
  · simpa using hv
end GroundTheory.FunctionField.Divisor
