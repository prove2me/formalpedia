-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_norm_le_mul_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:39.29206+00:00
-- url     : https://prove2.me/submissions/234ef4b8-a6a8-4604-926e-f50715797874

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [IsDiscreteValuationRing (normInteger K)] :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y : K, ‖y‖ < ‖x‖ → ‖y‖ ≤ q * ‖x‖ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (normInteger K)
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hunit : ∀ z : normInteger K, IsUnit z ↔ ‖(z : K)‖ = 1 := by
    intro z
    rw [normInteger_integers.isUnit_iff_valuation_eq_one, NormedField.valuation_apply,
      ← NNReal.coe_eq_one]
    rfl
  have hϖ1 : ‖(ϖ : K)‖ < 1 :=
    lt_of_le_of_ne (mem_normInteger.1 ϖ.2) fun h => hϖ.not_isUnit ((hunit ϖ).2 h)
  refine ⟨‖(ϖ : K)‖, norm_nonneg _, hϖ1, fun x y hxy => ?_⟩
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at hxy
    exact absurd hxy (not_lt.2 (norm_nonneg _))
  have hz : ‖y / x‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hx)]; exact hxy
  let z : normInteger K := ⟨y / x, mem_normInteger.2 hz.le⟩
  have hzmem : z ∈ IsLocalRing.maximalIdeal (normInteger K) :=
    (IsLocalRing.mem_maximalIdeal z).2 (mem_nonunits_iff.2 fun hu => hz.ne ((hunit z).1 hu))
  rw [hmax, Ideal.mem_span_singleton'] at hzmem
  obtain ⟨t, ht⟩ := hzmem
  have e : y / x = (t : K) * (ϖ : K) := (congrArg Subtype.val ht).symm
  have ht1 : ‖(t : K)‖ ≤ 1 := mem_normInteger.1 t.2
  have : ‖y‖ = ‖y / x‖ * ‖x‖ := by rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  rw [this, e, norm_mul]
  calc ‖(t : K)‖ * ‖(ϖ : K)‖ * ‖x‖ = ‖(t : K)‖ * (‖(ϖ : K)‖ * ‖x‖) := by ring
    _ ≤ 1 * (‖(ϖ : K)‖ * ‖x‖) := mul_le_mul_of_nonneg_right ht1 (by positivity)
    _ = ‖(ϖ : K)‖ * ‖x‖ := one_mul _
end GroundTheory.PAdicHodge
