-- Prove2me | solution 1 for DerivativeChainPrefixLaws.finite_linear_duality_of_min
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:45:45.576457+00:00
-- url     : https://prove2.me/submissions/9090fdf7-a15a-4f1d-bc11-d2d296e0e771

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
import Theorems.hex_20.hex_8f.Thm_DerivativeChainPrefixLaws_finite_positive_step
import Theorems.hex_f4.hex_77.Thm_DerivativeChainPrefixLaws_kernel_inactive_cone_dense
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
open scoped BigOperators Topology
open Filter
namespace DerivativeChainPrefixLaws
noncomputable section





theorem optimal_cost_kernel_nonneg {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (b : F) (p : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hA : A p=b)
    (hmin : ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → c p ≤ c q)
    (v : LinearMap.ker A) (hv : (v : ι → ℝ) ∈ inactiveCone p) : 0 ≤ c v := by
  obtain ⟨ε,hε,hq⟩ := finite_positive_step p v hp hv
  have hvA : A (v : ι → ℝ)=0 := v.property
  have hqA : A (p+ε • (v : ι → ℝ))=b := by simp only [map_add,map_smul,hA,hvA,smul_zero,add_zero]
  have hcost := hmin (p+ε • (v : ι → ℝ))
    (fun i => by simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hq i) hqA
  simp only [map_add,map_smul,smul_eq_mul] at hcost
  have he : ε*0 ≤ ε*c v := by linarith
  exact (mul_le_mul_iff_of_pos_left hε).mp he



end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPrefixLaws


theorem solution {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (b : F) (p p0 : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hA : A p=b) (hA0 : A p0=b) (hpos : ∀ i,0 < p0 i)
    (hmin : ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → c p ≤ c q) :
    ∃ y : F →ₗ[ℝ] ℝ,y b=c p ∧ ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → y (A q) ≤ c q := by
  classical
  let C := _root_.DerivativeChainPrefixLaws.inactiveCone p
  let f := c.toPMap (LinearMap.ker A)
  have hnonneg : ∀ x : f.domain,(x : ι → ℝ) ∈ C → 0 ≤ f x := by
    intro x hx
    exact _root_.DerivativeChainPrefixLaws.optimal_cost_kernel_nonneg A c b p hp hA hmin x hx
  have hdense : ∀ z : ι → ℝ,∃ x : f.domain,(x : ι → ℝ)+z ∈ C := by
    intro z
    exact _root_.DerivativeChainPrefixLaws.kernel_inactive_cone_dense A b p p0 hA hA0 hpos z
  obtain ⟨g,hgeq,hgpos⟩ := riesz_extension C f hnonneg hdense
  have hepos (i : ι) : Pi.single i (1:ℝ) ∈ C := by
    intro j hj
    by_cases hji : j=i <;> simp [Pi.single_apply,hji,eq_comm]
  have hg0 (i : ι) : 0 ≤ g (Pi.single i 1) := hgpos _ (hepos i)
  have heneg (i : ι) (hi : 0 < p i) : -Pi.single i (1:ℝ) ∈ C := by
    intro j hj
    have hji : j ≠ i := by
      intro he
      subst j
      exact (ne_of_gt hi) hj
    simp [Pi.single_apply,hji,eq_comm]
  have hgactive (i : ι) (hi : 0 < p i) : g (Pi.single i 1)=0 := by
    have hn := hgpos _ (heneg i hi)
    simp only [map_neg] at hn
    linarith [hg0 i]
  have hrepr : p=∑ i,p i • Pi.single i (1:ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,eq_comm]
  have hgp : g p=0 := by
    rw [hrepr,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : p i=0
    · simp [hi]
    · have hip : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hi)
      simp only [map_smul,smul_eq_mul,hgactive i hip,mul_zero]
  have hmem : c-g ∈ (LinearMap.ker A).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    have he := hgeq ⟨x,hx⟩
    change g x=c x at he
    simp only [LinearMap.sub_apply,he,sub_self]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker A] at hmem
  obtain ⟨y,hy⟩ := hmem
  have hyb : y b=c p := by
    have H := congrArg (fun h : (ι → ℝ) →ₗ[ℝ] ℝ => h p) hy
    change y (A p)=c p-g p at H
    simpa only [hA,hgp,sub_zero] using H
  refine ⟨y,hyb,?_⟩
  intro q hq
  have hqC : q ∈ C := by intro i hi; exact hq i
  have H := congrArg (fun h : (ι → ℝ) →ₗ[ℝ] ℝ => h q) hy
  change y (A q)=c q-g q at H
  linarith [hgpos q hqC]
