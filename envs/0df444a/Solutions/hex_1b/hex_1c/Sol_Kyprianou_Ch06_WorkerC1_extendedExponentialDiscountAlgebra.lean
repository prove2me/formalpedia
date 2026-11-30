-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:06:21.174255+00:00
-- url     : https://prove2.me/submissions/fc8c5946-45be-44ea-895a-10681edf0f8d

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution :
    let f (s : WithTop NNReal) : Real :=
      if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
    Measurable f ∧ Antitone f ∧ (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧
      f 0 = 1 ∧ f ⊤ = 0 ∧ ∀ a b, f (a+b) = f a*f b := by
  let f (s : WithTop NNReal) : Real :=
    if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
  have hf (a : NNReal) : f (a : WithTop NNReal) = Real.exp (-(a : Real)) := by
    unfold f
    rw [if_neg (WithTop.coe_ne_top : (a : WithTop NNReal) ≠ ⊤), WithTop.untopD_coe]
  have htop : f ⊤ = 0 := by simp [f]
  change Measurable f ∧ Antitone f ∧ (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧ f 0 = 1 ∧ f ⊤ = 0 ∧ ∀ a b, f (a+b) = f a*f b
  refine ⟨?_,?_,?_,?_,htop,?_⟩
  · exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const (Real.continuous_exp.measurable.comp
        (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)).neg)
  · intro a b hab
    cases a using WithTop.recTopCoe with
    | top => have he : b = ⊤ := top_le_iff.mp hab; simp [he]
    | coe a =>
      cases b using WithTop.recTopCoe with
      | top => rw [htop,hf]; positivity
      | coe b =>
        rw [hf,hf]
        exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast WithTop.coe_le_coe.mp hab))
  · intro a
    cases a using WithTop.recTopCoe with
    | top => simp [htop]
    | coe a =>
      rw [hf]
      exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr a.coe_nonneg)⟩
  · simpa using hf 0
  · intro a b
    cases a using WithTop.recTopCoe with
    | top => simp [htop]
    | coe a =>
      cases b using WithTop.recTopCoe with
      | top => rw [WithTop.add_top,htop,mul_zero]
      | coe b =>
        rw [← WithTop.coe_add,hf,hf,hf,NNReal.coe_add,neg_add,Real.exp_add]
