-- Prove2me | solution 1 for HKOT23.monomial_sum_replacement
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:28:40.805501+00:00
-- url     : https://prove2.me/submissions/9742f1d6-c6cf-4322-99ad-41814a60ddda

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

private theorem product_contraction_bound {I : Type*} (s : Finset I)
    (f g : I → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hprod : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) hgs
    have hfa := hf a (Finset.mem_insert_self a s)
    calc
      _ = ‖f a*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))+
          (f a-g a)*(∏ i ∈ s, g i)‖ := by congr 1; ring
      _ ≤ ‖f a*((∏ i ∈ s, f i)-(∏ i ∈ s, g i))‖+
          ‖(f a-g a)*(∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ ≤ 1*(∑ i ∈ s, ‖f i-g i‖)+‖f a-g a‖*1 := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hfa (ih hfs hgs) (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
      _ = _ := by ring


theorem solution {I J : Type*} (s : Finset I) (t : Finset J)
    (c : I → ℂ) (f g : I → J → ℂ) (η : ℝ)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1)
    (hf : ∀ i ∈ s, ∀ j ∈ t, ‖f i j‖ ≤ 1)
    (hg : ∀ i ∈ s, ∀ j ∈ t, ‖g i j‖ ≤ 1)
    (herror : ∀ i ∈ s, ∀ j ∈ t, ‖f i j-g i j‖ ≤ η) :
    ‖(∑ i ∈ s, c i*∏ j ∈ t, f i j) -
        ∑ i ∈ s, c i*∏ j ∈ t, g i j‖ ≤ s.card*(t.card*η) := by
  classical
  have hrow (i : I) (hi : i ∈ s) :
      ‖c i * (∏ j ∈ t, f i j) - c i * (∏ j ∈ t, g i j)‖ ≤ (t.card : ℝ) * η := by
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ 1 * ‖(∏ j ∈ t, f i j) - ∏ j ∈ t, g i j‖ :=
        mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)
      _ = ‖(∏ j ∈ t, f i j) - ∏ j ∈ t, g i j‖ := one_mul _
      _ ≤ ∑ j ∈ t, ‖f i j - g i j‖ :=
        product_contraction_bound t (f i) (g i) (hf i hi) (hg i hi)
      _ ≤ ∑ j ∈ t, η := Finset.sum_le_sum (herror i hi)
      _ = (t.card : ℝ) * η := by simp
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖c i * (∏ j ∈ t, f i j) - c i * (∏ j ∈ t, g i j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (t.card : ℝ) * η := Finset.sum_le_sum hrow
    _ = (s.card : ℝ) * ((t.card : ℝ) * η) := by simp


