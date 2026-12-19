-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_triangular_refinement
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:34:03.584619+00:00
-- url     : https://prove2.me/submissions/5f3c0f7c-f18f-4323-8756-611cb5aa2e8e

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_3a.hex_5f.Thm_DerivativeChainPrefixLaws_extreme_nonnegative_fiber_support
import Theorems.hex_20.hex_8f.Thm_DerivativeChainPrefixLaws_finite_positive_step
import Theorems.hex_f7.hex_e4.Thm_DerivativeChainPrefixLaws_scalar_area_superadd
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
import Theorems.hex_99.hex_3e.Thm_DerivativeChainPrefixLaws_uniform_tower_conditional_area
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem balancedWeights_iff_balanceMap {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (w : ι → ℝ) :
    BalancedWeights a u w ↔ (∀ i,0 ≤ w i) ∧ balanceMap a w=(1,u) := by
  simp only [BalancedWeights,balanceMap,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq]

theorem balanced_weights_isCompact {ι : Type*} [Fintype ι] (a : ι → ℂ) (u : ℂ) :
    IsCompact {w : ι → ℝ | BalancedWeights a u w} := by
  have hsub : {w : ι → ℝ | BalancedWeights a u w} ⊆
      Set.univ.pi (fun _ : ι => Set.Icc (0:ℝ) 1) := by
    intro w hw
    refine Set.mem_univ_pi.mpr (fun i => ⟨hw.1 i,?_⟩)
    have H := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    rwa [hw.2.1] at H
  have hclosed : IsClosed {w : ι → ℝ | BalancedWeights a u w} := by
    have he : {w : ι → ℝ | BalancedWeights a u w}=
        (⋂ i : ι,{w : ι → ℝ | 0 ≤ w i}) ∩
        ({w : ι → ℝ | (∑ i,w i)=1} ∩ {w : ι → ℝ | (∑ i,(w i:ℂ)*a i)=u}) := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,BalancedWeights]
    rw [he]
    refine IsClosed.inter (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i)))
      (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi (fun _ : ι => isCompact_Icc)).of_isClosed_subset hclosed hsub

end
end DerivativeChainPrefixLaws

end

section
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

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section

theorem matrixArea_add (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matrixArea A+matrixArea B ≤ matrixArea (A+B) := by
  have hA10 : A 1 0=A 0 1 := by simpa using hA.isHermitian.apply 0 1
  have hB10 : B 1 0=B 0 1 := by simpa using hB.isHermitian.apply 0 1
  have hAd : 0 ≤ A 0 0*A 1 1-(A 0 1)^2 := by
    simpa only [Matrix.det_fin_two,hA10,pow_two] using hA.det_nonneg
  have hBd : 0 ≤ B 0 0*B 1 1-(B 0 1)^2 := by
    simpa only [Matrix.det_fin_two,hB10,pow_two] using hB.det_nonneg
  have H := scalar_area_superadd (A 0 0) (A 0 1) (A 1 1) (B 0 0) (B 0 1) (B 1 1)
    hA.diag_nonneg hA.diag_nonneg hB.diag_nonneg hB.diag_nonneg hAd hBd
  simpa only [matrixArea,Matrix.det_fin_two,Matrix.add_apply,hA10,hB10,pow_two] using H

theorem matrixArea_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ) (hw : 0 ≤ w) :
    matrixArea (w • A)=w*matrixArea A := by
  simp only [matrixArea,Matrix.det_smul,Fintype.card_fin]
  rw [Real.sqrt_mul (sq_nonneg w),Real.sqrt_sq hw]

theorem sum_matrixArea_le {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i,(A i).PosSemidef) :
    (∑ i,matrixArea (A i)) ≤ matrixArea (∑ i,A i) := by
  classical
  have H (s : Finset ι) : (∑ i ∈ s,matrixArea (A i)) ≤ matrixArea (∑ i ∈ s,A i) := by
    induction s using Finset.induction_on with
    | empty => simp [matrixArea]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (add_le_add (le_refl (matrixArea (A i))) ih).trans
        (matrixArea_add (A i) (∑ j ∈ s,A j) (hA i)
          (Matrix.posSemidef_sum s (fun j _ => hA j)))
  simpa using H Finset.univ

theorem weighted_matrixArea_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0 ≤ w i)
    (A : ι → Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i,(A i).PosSemidef) :
    (∑ i,w i*matrixArea (A i)) ≤ matrixArea (∑ i,w i • A i) := by
  calc
    _ = ∑ i,matrixArea (w i • A i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [matrixArea_smul (A i) (w i) (hw i)]
    _ ≤ _ := sum_matrixArea_le (fun i => w i • A i) (fun i => (hA i).smul (hw i))

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section

theorem centeredMomentMatrix_posSemidef {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i,0 ≤ w i) (z : ι → ℂ) (u : ℂ) :
    (centeredMomentMatrix w z u).PosSemidef := by
  unfold centeredMomentMatrix
  apply Matrix.posSemidef_sum
  intro i _
  have hv : (vecMulVec (planarVector (z i-u)) (planarVector (z i-u))).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (planarVector (z i-u))
  exact hv.smul (hw i)

theorem centeredMomentMatrix_mixture {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (K : ι → κ → ℝ) (y : κ → ℂ) (u : ℂ) :
    centeredMomentMatrix (fun j => ∑ i,w i*K i j) y u=
      ∑ i,w i • centeredMomentMatrix (K i) y u := by
  simp only [centeredMomentMatrix,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_row_centroid (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    complexCentroid (r h)=r 0 0 := by
  induction h with
  | zero => simp [complexCentroid]
  | succ h ih =>
    rw [uniform_step_centroid r h (hstep h (by omega)),ih (by omega)]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_source_conditional_area (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∑ k ∈ Finset.range n,∑ i,(k+1:ℝ)⁻¹*
        matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) ≤
      matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  obtain ⟨r,htop,hsteps⟩ := uniform_polynomial_tower n a
  obtain ⟨K,hK,harea⟩ := uniform_tower_conditional_area r n hsteps
  have hu : r 0 0=complexCentroid a := by
    simpa only [htop] using (uniform_row_centroid r n hsteps n le_rfl).symm
  exact ⟨r,K,htop,hsteps,hK,by simpa only [hu,htop] using harea⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem balanced_weights_convex {ι : Type*} [Fintype ι] (a : ι → ℂ) (u : ℂ) :
    Convex ℝ {w : ι → ℝ | BalancedWeights a u w} := by
  have he : {w : ι → ℝ | BalancedWeights a u w}=
      {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ balanceMap a w=(1,u)} := by
    ext w
    exact balancedWeights_iff_balanceMap a u w
  rw [he]
  intro p hp q hq s t hs ht hst
  refine ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i)) (mul_nonneg ht (hq.1 i)),?_⟩
  simp only [map_add,map_smul,hp.2,hq.2,← add_smul,hst,one_smul]

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPrefixLaws
noncomputable section

theorem nonnegative_fiber_extremes_finite {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) :
    (Set.extremePoints ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b}).Finite := by
  classical
  let support : (ι → ℝ) → Finset ι := fun p => Finset.univ.filter (fun i => p i ≠ 0)
  apply Set.Finite.of_finite_image (f := support) (Set.toFinite _)
  intro p hp q hq heq
  have hz : A (q-p)=0 := by simp only [map_sub,hp.1.2,hq.1.2,sub_self]
  have hsupp : ∀ i,p i=0 → (q-p) i=0 := by
    intro i hpi
    have hqi : q i=0 := by
      by_contra H
      have hi : i ∈ support q := by simp [support,H]
      rw [← heq] at hi
      simpa [support,hpi] using hi
    simp only [Pi.sub_apply,hpi,hqi,sub_self]
  have H := extreme_nonnegative_fiber_kernel A b p (q-p) hp hz hsupp
  exact (sub_eq_zero.mp H).symm

theorem balanced_sparse_decomposition {ι : Type} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (w : ι → ℝ) (hw : BalancedWeights a u w) :
    ∃ (κ : Type) (inst : Fintype κ) (t : κ → ℝ) (p : κ → ι → ℝ),
      (∀ j,0 ≤ t j) ∧ (∑ j,t j=1) ∧
      (∀ j,BalancedWeights a u (p j) ∧ Fintype.card {i : ι // p j i ≠ 0} ≤ 3) ∧
      (∑ j,t j • p j)=w ∧
      (∑ j,t j*matrixArea (centeredMomentMatrix (p j) a u)) ≤
        matrixArea (centeredMomentMatrix w a u) := by
  classical
  let S : Set (ι → ℝ) := {p | BalancedWeights a u p}
  have hS : IsCompact S := balanced_weights_isCompact a u
  have hconv : Convex ℝ S := balanced_weights_convex a u
  have he : S={p : ι → ℝ | (∀ i,0 ≤ p i) ∧ balanceMap a p=(1,u)} := by
    ext p
    exact balancedWeights_iff_balanceMap a u p
  have hfinite : (Set.extremePoints ℝ S).Finite := by
    rw [he]
    exact nonnegative_fiber_extremes_finite (balanceMap a) (1,u)
  have hHull : convexHull ℝ (Set.extremePoints ℝ S)=S := by
    have H := closure_convexHull_extremePoints hS hconv
    rwa [(hfinite.isClosed_convexHull (𝕜 := ℝ)).closure_eq] at H
  have hwhull : w ∈ convexHull ℝ (Set.extremePoints ℝ S) := by rwa [hHull]
  obtain ⟨κ,inst,t,p,ht0,hts,hp,heq⟩ := mem_convexHull_iff_exists_fintype.mp hwhull
  letI : Fintype κ := inst
  have hpdata (j : κ) : BalancedWeights a u (p j) ∧ Fintype.card {i : ι // p j i ≠ 0} ≤ 3 := by
    have H := extreme_nonnegative_fiber_support (balanceMap a) (1,u) (p j) (by rw [← he]; exact hp j)
    have hdim : Module.finrank ℝ (ℝ × ℂ)=3 := by simp [Module.finrank_prod]
    exact ⟨(hp j).1,hdim ▸ H⟩
  have hweights : (fun i => ∑ j,t j*p j i)=w := by
    funext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun heq i
  have hM : (∑ j,t j • centeredMomentMatrix (p j) a u)=centeredMomentMatrix w a u := by
    rw [← centeredMomentMatrix_mixture,hweights]
  have harea := weighted_matrixArea_le t ht0 (fun j => centeredMomentMatrix (p j) a u)
    (fun j => centeredMomentMatrix_posSemidef (p j) (hpdata j).1.1 a u)
  rw [hM] at harea
  exact ⟨κ,inst,t,p,ht0,hts,hpdata,heq,harea⟩

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_source_triangular_refinement (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (κ : UniformTransitionNode n → Type) (inst : ∀ s,Fintype (κ s))
      (t : (s : UniformTransitionNode n) → κ s → ℝ)
      (p : (s : UniformTransitionNode n) → κ s → Fin (s.1.val+2) → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ s : UniformTransitionNode n,(∀ j,0 ≤ t s j) ∧ (∑ j,t s j=1) ∧
        (∀ j,BalancedWeights (r (s.1.val+1)) (r s.1.val s.2) (p s j) ∧
          Fintype.card {i : Fin (s.1.val+2) // p s j i ≠ 0} ≤ 3) ∧
        (∑ j,t s j • p s j)=K s.1.val s.2 ∧
        (∑ j,t s j*matrixArea (centeredMomentMatrix (p s j) (r (s.1.val+1)) (r s.1.val s.2))) ≤
          matrixArea (conditionalCovariance (K s.1.val) (r s.1.val) (r (s.1.val+1)) s.2)) ∧
      (∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
        (∑ j : κ ⟨k,i⟩,t ⟨k,i⟩ j*matrixArea (centeredMomentMatrix (p ⟨k,i⟩ j)
          (r (k.val+1)) (r k.val i)))) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  obtain ⟨r,K,htop,hstep,hK,harea⟩ := actual_source_conditional_area n a
  have hex (s : UniformTransitionNode n) := balanced_sparse_decomposition
    (r (s.1.val+1)) (r s.1.val s.2) (K s.1.val s.2)
    ⟨(hK s.1.val s.1.isLt).1 s.2,(hK s.1.val s.1.isLt).2.1 s.2,
      (hK s.1.val s.1.isLt).2.2.1 s.2⟩
  choose κ inst t p ht hs hp heq hlocal using hex
  letI (s : UniformTransitionNode n) : Fintype (κ s) := inst s
  refine ⟨r,K,κ,inst,t,p,htop,hstep,hK,?_,?_⟩
  · intro s
    exact ⟨ht s,hs s,hp s,heq s,hlocal s⟩
  · calc
      _ ≤ ∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
          matrixArea (conditionalCovariance (K k.val) (r k.val) (r (k.val+1)) i) := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hlocal ⟨k,i⟩) (by positivity)
      _ = ∑ k ∈ Finset.range n,∑ i : Fin (k+1),(k+1:ℝ)⁻¹*
          matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i) :=
        Fin.sum_univ_eq_sum_range (fun k => ∑ i : Fin (k+1),(k+1:ℝ)⁻¹*
          matrixArea (conditionalCovariance (K k) (r k) (r (k+1)) i)) n
      _ ≤ _ := harea

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (κ : UniformTransitionNode n → Type) (inst : ∀ s,Fintype (κ s))
      (t : (s : UniformTransitionNode n) → κ s → ℝ)
      (p : (s : UniformTransitionNode n) → κ s → Fin (s.1.val+2) → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ s : UniformTransitionNode n,(∀ j,0 ≤ t s j) ∧ (∑ j,t s j=1) ∧
        (∀ j,BalancedWeights (r (s.1.val+1)) (r s.1.val s.2) (p s j) ∧
          Fintype.card {i : Fin (s.1.val+2) // p s j i ≠ 0} ≤ 3) ∧
        (∑ j,t s j • p s j)=K s.1.val s.2 ∧
        (∑ j,t s j*matrixArea (centeredMomentMatrix (p s j) (r (s.1.val+1)) (r s.1.val s.2))) ≤
          matrixArea (conditionalCovariance (K s.1.val) (r s.1.val) (r (s.1.val+1)) s.2)) ∧
      (∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
        (∑ j : κ ⟨k,i⟩,t ⟨k,i⟩ j*matrixArea (centeredMomentMatrix (p ⟨k,i⟩ j)
          (r (k.val+1)) (r k.val i)))) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by
  exact DerivativeChainPrefixLaws.actual_source_triangular_refinement n a
