-- Prove2me | solution 1 for multiplicativeWithTopLifetimeFiniteOrInfiniteAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:40:53.989562+00:00
-- url     : https://prove2.me/submissions/3d2e7d59-d7b2-45e5-988c-83dfcd350c4a

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → WithTop NNReal) (hD : Measurable D)
    (hMul : ∀ s t : NNReal,
      P {w | ((s+t:NNReal):WithTop NNReal) < D w} =
        P {w | (s:WithTop NNReal) < D w} * P {w | (t:WithTop NNReal) < D w}) :
    (∀ᵐ w ∂P, D w = ⊤) ∨ (∀ᵐ w ∂P, D w ≠ ⊤) := by
  let a := P {w | ((1:NNReal):WithTop NNReal) < D w}
  have ha : a ≤ 1 := prob_le_one
  have hPow (n : ℕ) : P {w | ((n:NNReal):WithTop NNReal) < D w} = a^n ∨ n=0 := by
    induction n with
    | zero => exact Or.inr rfl
    | succ n hn =>
      left
      rcases hn with hn | rfl
      · rw [Nat.cast_succ,hMul,hn,pow_succ]
      · simp [a]
  by_cases hOne : a=1
  · apply Or.inl
    have hAe (n : ℕ) : ∀ᵐ w ∂P, (((n+1:ℕ):NNReal):WithTop NNReal) < D w := by
      apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hD)).2
      rcases hPow (n+1) with he|he
      · rw [he,hOne,one_pow]
      · omega
    have hAll := ae_all_iff.mpr hAe
    filter_upwards [hAll] with w hw
    by_contra hN
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp hN
    obtain ⟨n,hn⟩ := exists_nat_ge d
    have hw' := hw n
    rw [← hd,WithTop.coe_lt_coe,Nat.cast_succ] at hw'
    exact (not_lt_of_ge (hn.trans (le_add_of_nonneg_right zero_le_one))) hw'
  · apply Or.inr
    have ha' : a < 1 := lt_of_le_of_ne ha hOne
    let u := P {w | D w = ⊤}
    have hU (n : ℕ) : u ≤ a^n := by
      cases n with
      | zero => simpa [u] using (prob_le_one (μ := P) (s := {w | D w=⊤}))
      | succ n =>
        rcases hPow (n+1) with hp|hp
        · rw [← hp]
          apply measure_mono
          intro w hw
          change D w = ⊤ at hw
          change (((n+1:ℕ):NNReal):WithTop NNReal) < D w
          rw [hw]
          exact WithTop.coe_lt_top _
        · omega
    have hLim : Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha'
    have he : u = 0 := nonpos_iff_eq_zero.mp
      (le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := u)) hLim hU)
    rw [ae_iff]
    simpa only [not_not] using he
