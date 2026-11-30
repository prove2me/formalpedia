-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.finiteGridResidualMaximalBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:59:37.545547+00:00
-- url     : https://prove2.me/submissions/279a0942-b92d-4e06-b53e-331369a1e938

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F : Nat → MeasurableSpace Omega)
    (hF : Monotone F) (hLe : ∀ i, F i ≤ (inferInstance : MeasurableSpace Omega))
    (Z : Nat → Omega → Real) (V : Omega → Real)
    (hZ : ∀ i, Measurable[F i] (Z i)) (hZi : ∀ i, Integrable (Z i) P)
    (hVi : Integrable V P) (a e : Real) (ha : 0 ≤ a) (he : a < e)
    (hEst : ∀ i E, MeasurableSet[F i] E →
      |∫ w in E, Z i w ∂P| ≤ (∫ w in E, |V w| ∂P) + a * P.real E)
    (N : Nat) :
    (e-a) * P.real {w | ∃ i ∈ Finset.range N, e < Z i w} ≤
      ∫ w, |V w| ∂P := by
  classical
  let E (i : Nat) : Set Omega := {w | e < Z i w ∧ ∀ j < i, Z j w ≤ e}
  have hE (i : Nat) : MeasurableSet[F i] (E i) := by
    have heq : E i = {w | e < Z i w} ∩ ⋂ j : {j : Nat // j < i}, {w | Z j.1 w ≤ e} := by
      ext w
      simp [E]
    rw [heq]
    refine (measurableSet_lt measurable_const (hZ i)).inter (MeasurableSet.iInter fun j => ?_)
    exact measurableSet_le ((hZ j.1).mono (hF j.2.le) le_rfl) measurable_const
  have hEm (i : Nat) : MeasurableSet (E i) := hLe i _ (hE i)
  have hd : Set.Pairwise (↑(Finset.range N) : Set Nat) (Disjoint on E) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro w hwi hwj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (not_lt_of_ge (hwj.2 i h)) hwi.1
    · exact (not_lt_of_ge (hwi.2 j h)) hwj.1
  have hUnion : {w | ∃ i ∈ Finset.range N, e < Z i w} = ⋃ i ∈ Finset.range N, E i := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,Finset.mem_range]
    constructor
    · rintro ⟨i,hi,hwi⟩
      have hEx : ∃ j : Nat, e < Z j w := ⟨i,hwi⟩
      refine ⟨Nat.find hEx,(Nat.find_min' hEx hwi).trans_lt hi, Nat.find_spec hEx,?_⟩
      intro j hj
      exact le_of_not_gt (Nat.find_min hEx hj)
    · rintro ⟨i,hi,hwi⟩
      exact ⟨i,hi,hwi.1⟩
  have hterm (i : Nat) : (e-a) * P.real (E i) ≤ ∫ w in E i, |V w| ∂P := by
    have hlow := setIntegral_mono_on
      (integrable_const e).integrableOn (hZi i).integrableOn (hEm i)
      (fun w hw => (hw.1 : e < Z i w).le)
    rw [setIntegral_const,smul_eq_mul] at hlow
    have hup := hEst i (E i) (hE i)
    have hle := le_abs_self (∫ w in E i, Z i w ∂P)
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => hterm i)
  have hM : P.real (⋃ i ∈ Finset.range N, E i) =
      ∑ i ∈ Finset.range N, P.real (E i) := by
    unfold Measure.real
    rw [measure_biUnion_finset hd (fun i _ => hEm i), ENNReal.toReal_sum]
    exact fun i _ => measure_ne_top P (E i)
  rw [← Finset.mul_sum, ← hM, ← integral_biUnion_finset (Finset.range N)
    (fun i _ => hEm i) hd (fun i _ => hVi.abs.integrableOn)] at hsum
  rw [hUnion]
  exact hsum.trans (setIntegral_le_integral hVi.abs (Eventually.of_forall fun w => abs_nonneg (V w)))
