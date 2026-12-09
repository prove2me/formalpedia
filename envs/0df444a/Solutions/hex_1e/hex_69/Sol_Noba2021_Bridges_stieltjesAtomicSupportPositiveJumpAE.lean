-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesAtomicSupportPositiveJumpAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:10:17.727424+00:00
-- url     : https://prove2.me/submissions/b094d86d-ca0c-46b3-a402-5ce1cf96c817

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (T : ℝ)
    (S : Set ℝ) (hS : S.Countable) (hA : (A.measure.restrict (Ioc 0 T)) Sᶜ=0) :
    ∀ᵐ t ∂A.measure.restrict (Ioc 0 T), 0<A t-Function.leftLim A t := by
  let μ := A.measure.restrict (Ioc 0 T)
  have hAS : ∀ᵐ t ∂μ,t∈S := ae_iff.mpr hA
  let N := {t∈S | A t-Function.leftLim A t≤0}
  have hN : N.Countable := hS.mono (fun _ h => h.1)
  have hN0 : μ N=0 := by
    letI : Countable N := hN.to_subtype
    rw [← Set.iUnion_of_singleton_coe N,measure_iUnion_null_iff]
    intro z
    let t : ℝ := z
    have ht : t∈N := z.2
    have H : A.measure {t}=0 := by
      rw [← Icc_self t,A.measure_Icc]
      exact ENNReal.ofReal_eq_zero.mpr ht.2
    exact le_antisymm ((Measure.restrict_le_self (μ:=A.measure) (s:=Ioc 0 T) {t}).trans_eq H) bot_le
  have HN : ∀ᵐ t ∂μ,t∉N := ae_iff.mpr (by change μ {z | ¬ z ∉ N}=0; simpa only [Classical.not_not,Set.setOf_mem_eq] using hN0)
  filter_upwards [hAS,HN] with t ht ht'
  exact lt_of_not_ge (fun h => ht' ⟨ht,h⟩)
