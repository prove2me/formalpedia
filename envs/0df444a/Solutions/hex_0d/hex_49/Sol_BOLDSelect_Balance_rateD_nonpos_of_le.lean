-- Prove2me | solution 1 for BOLDSelect.Balance.rateD_nonpos_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:35:59.20694+00:00
-- url     : https://prove2.me/submissions/44ad722b-3c2c-42c4-8ab2-9091d4d8c85c

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom

open MeasureTheory Filter Topology Set
open BOLDSelect.Balance
open scoped ENNReal

namespace BOLDSelect.Balance.Aux

end BOLDSelect.Balance.Aux

open BOLDSelect.Balance BOLDSelect.Balance.Aux

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hint : Integrable id (Fam x θ))
    (hmean : ∫ t, t ∂(Fam x θ) = θ) (u : ℝ) (hu : u ≤ θ)
    (hdom : ∀ v ∈ Icc u θ, (v, θ) ∈ effDom Fam x) : rateD Fam x u θ ≤ 0 := by
  rcases hu.eq_or_lt with rfl | hlt
  · rw [rateD_self_eq_zero Fam x u hP hint hmean]
  have hfin : ∀ v ∈ Icc u θ, rateI Fam x v θ ≠ ⊤ := fun v hv => interior_subset (hdom v hv)
  have hconv := rateI_toReal_convexOn Fam x θ hP (Icc u θ) (convex_Icc u θ) hfin
  have hd := rateI_differentiableAt_of_mem_effDom Fam x u θ hP (hdom u ⟨le_rfl, hu⟩)
  have := hconv.deriv_le_slope ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hlt hd
  unfold rateD
  refine this.trans ?_
  rw [slope_def_field, rateI_self_eq_zero Fam x θ hP hint hmean, EReal.toReal_zero]
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith [EReal.toReal_nonneg (rateI_nonneg Fam x u θ hP)]
  · linarith

