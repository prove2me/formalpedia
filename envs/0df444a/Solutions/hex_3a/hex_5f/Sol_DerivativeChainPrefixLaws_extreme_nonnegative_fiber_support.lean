-- Prove2me | solution 1 for DerivativeChainPrefixLaws.extreme_nonnegative_fiber_support
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:45:46.805962+00:00
-- url     : https://prove2.me/submissions/4f2347eb-148e-4f09-bc53-4fb2227853b6

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
import Theorems.hex_20.hex_8f.Thm_DerivativeChainPrefixLaws_finite_positive_step
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem extreme_nonnegative_fiber_kernel {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (p v : ι → ℝ)
    (hp : p ∈ Set.extremePoints ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b})
    (hv : A v=0) (hsupp : ∀ i,p i=0 → v i=0) : v=0 := by
  have hcone : v ∈ inactiveCone p := fun i hi => by rw [hsupp i hi]
  have hcone' : -v ∈ inactiveCone p := fun i hi => by simp [hsupp i hi]
  obtain ⟨s,hs,hplus⟩ := finite_positive_step p v hp.1.1 hcone
  obtain ⟨t,ht,hminus⟩ := finite_positive_step p (-v) hp.1.1 hcone'
  let e := min s t
  have he : 0 < e := lt_min hs ht
  have hsmall (v' : ι → ℝ) (s' : ℝ) (hse : e ≤ s')
      (hstep : ∀ i,0 ≤ p i+s'*v' i) : ∀ i,0 ≤ p i+e*v' i := by
    intro i
    by_cases hi : 0 ≤ v' i
    · exact add_nonneg (hp.1.1 i) (mul_nonneg he.le hi)
    · have H := mul_le_mul_of_nonpos_right hse (le_of_not_ge hi)
      linarith [hstep i]
  have hq : p+e • v ∈ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b} := by
    refine ⟨hsmall v s (min_le_left _ _) hplus,?_⟩
    simp only [map_add,map_smul,hp.1.2,hv,smul_zero,add_zero]
  have hr : p-e • v ∈ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b} := by
    refine ⟨?_,?_⟩
    · intro i
      simpa only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,mul_neg,sub_eq_add_neg]
        using hsmall (-v) t (min_le_right _ _) hminus i
    · simp only [map_sub,map_smul,hp.1.2,hv,smul_zero,sub_zero]
  have hseg : p ∈ openSegment ℝ (p+e • v) (p-e • v) := mem_openSegment_add_sub p (e • v)
  have heq := hp.2 hq hr hseg
  ext i
  have H := congrFun heq i
  change p i+e*v i=p i at H
  have hz : e*v i=0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt he)




end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPrefixLaws





theorem solution {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (p : ι → ℝ)
    (hp : p ∈ Set.extremePoints ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b}) :
    Fintype.card {i : ι // p i ≠ 0} ≤ Module.finrank ℝ F := by
  classical
  let e : {i : ι // p i ≠ 0} → ι → ℝ := fun i j => if j=i.val then 1 else 0
  have hli : LinearIndependent ℝ (fun i => A (e i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let v : ι → ℝ := ∑ j,c j • e j
    have hv : A v=0 := by simpa only [v,map_sum,map_smul] using hc
    have hsupp : ∀ j,p j=0 → v j=0 := by
      intro j hj
      simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_eq_zero
      intro k _
      have hne : j ≠ k.val := by intro he; exact k.property (he ▸ hj)
      simp [e,hne]
    have hz := _root_.DerivativeChainPrefixLaws.extreme_nonnegative_fiber_kernel A b p v hp hv hsupp
    have heq := congrFun hz i.val
    have hv_i : v i.val=c i := by
      simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      have he (j : {i : ι // p i ≠ 0}) :
          c j*e j i.val=if j=i then c i else 0 := by
        by_cases h : j=i
        · subst j; simp [e]
        · have hval : i.val ≠ j.val := by intro he; exact h (Subtype.ext he.symm)
          simp [e,h,hval]
      simp_rw [he]
      simp
    simpa only [hv_i,Pi.zero_apply] using heq
  exact hli.fintype_card_le_finrank
