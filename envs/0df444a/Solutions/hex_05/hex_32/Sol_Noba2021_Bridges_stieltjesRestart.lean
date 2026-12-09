-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:17:15.355313+00:00
-- url     : https://prove2.me/submissions/0517a228-b99d-4e3c-9a85-62eef3299b0a

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (s : ℝ) :
    ∃ B : StieltjesFunction ℝ,
      (∀ t, B t = max 0 (A t - A s)) ∧ B.measure = A.measure.restrict (Ioi s) := by
  let B : StieltjesFunction ℝ :=
    ⟨fun t => max 0 (A t-A s),monotone_const.max (fun _ _ h => sub_le_sub_right (A.mono h) _),
      fun t => continuousWithinAt_const.max ((A.right_continuous t).sub continuousWithinAt_const)⟩
  refine ⟨B,fun _ => rfl,?_⟩
  apply Measure.ext_of_Ioc
  intro l r hlr
  rw [B.measure_Ioc,Measure.restrict_apply measurableSet_Ioc]
  change ENNReal.ofReal (max 0 (A r-A s) - max 0 (A l-A s)) =
    A.measure (Ioc l r ∩ Ioi s)
  by_cases h : s ≤ l
  · have H : Ioc l r ∩ Ioi s = Ioc l r := inter_eq_left.mpr
      (fun z hz => h.trans_lt hz.1)
    rw [H,A.measure_Ioc,max_eq_right (sub_nonneg.mpr (A.mono (h.trans hlr.le))),
      max_eq_right (sub_nonneg.mpr (A.mono h))]
    congr 1
    ring
  · by_cases h' : s ≤ r
    · have H : Ioc l r ∩ Ioi s = Ioc s r := by
        ext t
        simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
        exact ⟨fun ht => ⟨ht.2,ht.1.2⟩,fun ht => ⟨⟨(lt_of_not_ge h).trans ht.1,ht.2⟩,ht.1⟩⟩
      rw [H,A.measure_Ioc,max_eq_right (sub_nonneg.mpr (A.mono h')),
        max_eq_left (sub_nonpos.mpr (A.mono (le_of_not_ge h))),sub_zero]
    · have H : Ioc l r ∩ Ioi s = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro z hz
        exact (lt_of_not_ge h').not_ge (hz.2.le.trans hz.1.2)
      rw [H,measure_empty,max_eq_left (sub_nonpos.mpr (A.mono (le_of_not_ge h'))),
        max_eq_left (sub_nonpos.mpr (A.mono (le_of_not_ge h))),sub_self,ENNReal.ofReal_zero]
