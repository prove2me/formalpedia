-- Prove2me | solution 1 for iidExponentialClockOvershootWithPathTestsV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:18:58.048262+00:00
-- url     : https://prove2.me/submissions/768e8d12-4b1f-46e8-af1a-72c6932e9575

import Theorems.hex_75.hex_35.Thm_freshMarkIndependentOfAllOtherMarksAndPathV8
import Theorems.hex_33.hex_c1.Thm_exponentialMarkedFirstCrossingLawV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory ProbabilityTheory MeasurableSpace Set
set_option autoImplicit false
open scoped NNReal ENNReal
private theorem freshMarkIndependentOfMaskedMarksAndPathV8
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (n : Nat) :
    IndepFun (fun w => ((fun j : Nat => if j = n then (0 : NNReal) else M j w),
      (fun t => X t w))) (M n) P := by
  let K := {j : Nat // j ≠ n}
  let extend (f : K → NNReal) (j : Nat) := if h : j = n then (0 : NNReal) else f ⟨j,h⟩
  have hm : Measurable extend := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j = n
    · simpa only [extend,dif_pos h] using (measurable_const : Measurable (fun _ : K → NNReal => (0 : NNReal)))
    · simpa only [extend,dif_neg h] using (measurable_pi_apply (⟨j,h⟩ : K))
  let φ (q : (K → NNReal) × (I → E)) := (extend q.1,q.2)
  have hf : Measurable φ := (hm.comp measurable_fst).prodMk measurable_snd
  have hh := (freshMarkIndependentOfAllOtherMarksAndPathV8 P M X hM hX hIID hPath n).comp hf measurable_id
  convert hh using 1
  funext w
  apply Prod.ext
  · funext j
    by_cases h : j = n <;> simp [h,φ,extend,Function.comp_def]
  · rfl

  · rfl
theorem solution
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < M n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (S : Nat → Set ((Nat → NNReal) × (I → E))) (hS : ∀ n, MeasurableSet (S n))
    (s : NNReal) (residual : Ω → NNReal) (hRes : Measurable residual)
    (hR : ∀ n w, ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n →
      (∑ j ∈ Finset.range n, M j w) ≤ s → s < (∑ j ∈ Finset.range (n+1), M j w) →
      residual w = (∑ j ∈ Finset.range (n+1), M j w) - s) :
    let D (n : Nat) : Set Ω :=
      {w | ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n ∧
        (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w)}
    Measure.map residual (P.restrict (⋃ n, D n)) = (P (⋃ n, D n)) • ν := by
  classical
  dsimp only
  let A := (Nat → NNReal) × (I → E)
  let past (n : Nat) (w : Ω) : A :=
    ((fun j => if j = n then (0 : NNReal) else M j w),(fun t => X t w))
  let score (n : Nat) (a : A) : NNReal := ∑ j ∈ Finset.range n, a.1 j
  have hPast (n : Nat) : Measurable (past n) := by
    apply Measurable.prodMk _ (measurable_pi_lambda _ hX)
    apply measurable_pi_lambda
    intro j
    by_cases h : j = n
    · simpa only [h,if_true] using (measurable_const : Measurable (fun _ : Ω => (0 : NNReal)))
    · simpa only [h,if_false] using hM j
  have hScore (n : Nat) : Measurable (score n) :=
    Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)
  have hInd (n : Nat) : Measure.map (fun w => (past n w,M n w)) P =
      (Measure.map (past n) P).prod (Measure.map (M n) P) :=
    (freshMarkIndependentOfMaskedMarksAndPathV8 P M X hM hX hIID hPath n).map_prod_eq_prod_map_map
      (hPast n).aemeasurable (hM n).aemeasurable
  have hScoreEq (n : Nat) (w : Ω) : score n (past n w) = ∑ j ∈ Finset.range n, M j w := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ n := (Finset.mem_range.mp hj).ne
    simp [past,hne]
  have hStep (n : Nat) (w : Ω) : score (n+1) (past (n+1) w) =
      score n (past n w) + M n w := by
    simp only [hScoreEq,Finset.sum_range_succ]
  have hH (n : Nat) (w : Ω) (ha : past n w ∈ S n) (hb : score n (past n w) ≤ s)
      (hc : s < score (n+1) (past (n+1) w)) :
      residual w = score (n+1) (past (n+1) w) - s := by
    rw [hScoreEq] at hb hc ⊢
    exact hR n w ha hb hc
  simpa only [hScoreEq] using exponentialMarkedFirstCrossingLawV8 P past M hPast hM hInd ν hν rate hExp
    score hScore hStep S hS s residual hRes hH

