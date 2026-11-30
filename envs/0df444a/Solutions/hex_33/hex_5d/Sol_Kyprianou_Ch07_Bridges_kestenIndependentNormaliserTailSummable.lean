-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.kestenIndependentNormaliserTailSummable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:42:05.107035+00:00
-- url     : https://prove2.me/submissions/ba7bd94d-869f-44f4-a7f5-ecbd47547619

import Theorems.hex_ec.hex_0e.Thm_Kyprianou_Ch07_Bridges_kestenLowerEnvelopeProbabilityBound
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (W : Nat → Xi → Real) (hW : ∀ i, Measurable (W i))
    (a : Nat → Omega → Real) (ha : ∀ n, Measurable (a n)) (haPos : ∀ n w, 0 < a n w)
    (hsmall : ∀ n w x, 0 < n → a n w < x →
      ∃ k : Nat, n ≤ k ∧ (∑ i ∈ Finset.range k,Z i w)/(k:Real) < x/(n:Real))
    (hTail : (∑' n : Nat, (P.prod Q) {z | (∑ i ∈ Finset.range n,Z i z.1) < 4*W n z.2}) < ⊤) :
    ∀ᵐ w ∂P, (∑' n : Nat, Q {v | a n w < W n v}) < ⊤ := by
  classical
  let S := fun (n : Nat) (w : Omega) => ∑ i ∈ Finset.range n, Z i w
  let A := fun n : Nat => {z : Omega × Xi | a n z.1 < W n z.2}
  let B := fun n : Nat => {z : Omega × Xi | S n z.1 < 4*W n z.2}
  have hS (n : Nat) : Measurable (S n) := Finset.measurable_fun_sum _ fun i _ => hm i
  have hAm (n : Nat) : MeasurableSet (A n) :=
    measurableSet_lt ((ha n).comp measurable_fst) ((hW n).comp measurable_snd)
  have hBm (n : Nat) : MeasurableSet (B n) :=
    measurableSet_lt ((hS n).comp measurable_fst) (measurable_const.mul ((hW n).comp measurable_snd))
  have hbound (n : Nat) (hn : 0 < n) : P.prod Q (A n) ≤ 32 * P.prod Q (B n) := by
    rw [Measure.prod_apply_symm (hAm n),Measure.prod_apply_symm (hBm n),← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono
    intro v
    change P {w | a n w < W n v} ≤ 32 * P {w | S n w < 4*W n v}
    by_cases hv : 0 < W n v
    · have hs : {w | a n w < W n v} ⊆
          {w | ∃ k : Nat, n ≤ k ∧ S k w/(k:Real) < (4*W n v)/(4*(n:Real))} := by
        intro w hw
        obtain ⟨k,hk,hks⟩ := hsmall n w (W n v) hn hw
        refine ⟨k,hk,?_⟩
        have he : (4*W n v)/(4*(n:Real)) = W n v/(n:Real) := by ring
        rwa [he]
      exact (measure_mono hs).trans
        (Kyprianou.Ch07.Bridges.kestenLowerEnvelopeProbabilityBound
          P Z hm hi hId hnon n hn (4*W n v) (by positivity))
    · have he : {w | a n w < W n v} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro w hw
        exact hv ((haPos n w).trans hw)
      rw [he,measure_empty]
      exact zero_le
  have hAT : (∑' n : Nat, P.prod Q (A n)) < ⊤ := by
    by_contra! h
    have ht : (∑' n : Nat, P.prod Q (A n)) = ⊤ := top_le_iff.mp h
    have hts := ENNReal.tsum_add_one_eq_top ht (measure_ne_top _ _)
    have hcomp : (∑' n : Nat, P.prod Q (A (n+1))) ≤ 32*(∑' n : Nat, P.prod Q (B n)) := by
      calc
        _ ≤ ∑' n : Nat, 32 * P.prod Q (B (n+1)) := ENNReal.tsum_le_tsum fun n => hbound _ (by omega)
        _ = 32*(∑' n : Nat, P.prod Q (B (n+1))) := ENNReal.tsum_mul_left
        _ ≤ _ := by
          have hh : (∑' n : Nat, P.prod Q (B (n+1))) ≤ ∑' n : Nat, P.prod Q (B n) :=
            ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
          exact mul_le_mul_of_nonneg_left hh (by positivity)
    rw [hts] at hcomp
    exact (not_le_of_gt (ENNReal.mul_lt_top (by norm_num) hTail)) hcomp
  let f := fun (n : Nat) (w : Omega) => Q {v | a n w < W n v}
  have hf (n : Nat) : Measurable (f n) := measurable_measure_prodMk_left (hAm n)
  have hfInt (n : Nat) : (∫⁻ w, f n w ∂P) = P.prod Q (A n) :=
    (Measure.prod_apply (hAm n)).symm
  have hI : (∫⁻ w, ∑' n : Nat, f n w ∂P) < ⊤ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    simpa only [hfInt] using hAT
  exact ae_lt_top (Measurable.tsum hf) hI.ne
