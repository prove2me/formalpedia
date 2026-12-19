-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_retained_prefix_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:12:23.416729+00:00
-- url     : https://prove2.me/submissions/4ca3999c-4ee5-4fd3-9f79-da0713f84e36

import Mathlib
import Definitions.hex_b2.hex_8f.Def_DerivativeChainAnalytic_BarycentricMoments
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_74.hex_dc.Def_DerivativeChainAnalytic_RootProbabilityExtension
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_e6.hex_83.Thm_DerivativeChainContinuation_finite_weighted_variance
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_c3.hex_f4.Thm_DerivativeChainPhaseLock_root_probability_extension
import Theorems.hex_8f.hex_98.Thm_DerivativeChainPrivate_exists_nonpos_of_probability_mean_zero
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

section
open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChain


theorem rootProbability_nonneg (P : ℂ[X]) (z : ℂ) (w : P.roots.toFinset) :
    0 ≤ rootProbability P z w := by
  exact div_nonneg (P.derivRootWeight_nonneg z w)
    (Finset.sum_nonneg fun v _ => P.derivRootWeight_nonneg z v)

end DerivativeChain



open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChainPrivate


end DerivativeChainPrivate


end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open scoped BigOperators

theorem finite_weighted_exists_le_mean {ι : Type} [Fintype ι]
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1) :
    ∃ i, f i ≤ ∑ j, w j*f j := by
  have he : (∑ i, w i*(f i-∑ j, w j*f j))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_self]
  obtain ⟨i,hi⟩ := DerivativeChainPrivate.exists_nonpos_of_probability_mean_zero w _ hw hs he
  exact ⟨i,by linarith⟩

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
universe v
namespace DerivativeChainPrefixLaws
noncomputable section

theorem chain_endpoint_slot {n : ℕ} (a : Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ)
    (hz : IsChain a z) : ∃ j, z (Fin.last n)=a j := by
  have he : (∏ j, (z (Fin.last n)-a j))=0 := by
    simpa only [row,Fin.val_last,Nat.sub_self,Function.iterate_zero_apply,fromRoots,
      eval_prod,eval_sub,eval_X,eval_C] using hz (Fin.last n)
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he
  exact ⟨j,sub_eq_zero.mp hj⟩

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

theorem finite_variance_disk {ι : Type} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (u o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hm : ∑ i,(w i:ℂ)*z i=u)
    (hz : ∀ i,‖z i-o‖ ≤ R) :
    (∑ i,w i*‖z i-u‖^2) ≤ R^2-‖u-o‖^2 := by
  have hv := finite_weighted_variance w z u o hs hm
  have hb : (∑ i,w i*‖z i-o‖^2) ≤ R^2 := by
    calc
      _ ≤ ∑ i,w i*R^2 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hR).2 (hz i)) (hw i))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  linarith

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
noncomputable section

theorem sqrt_suffix_merge (h x y : ℝ) (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (h*x)+Real.sqrt y ≤ Real.sqrt ((h+1)*(x+y)) := by
  have H := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
    (f := ![h,1]) (g := ![x,y])
    (by intro i; fin_cases i <;> simp [hh]) (by intro i; fin_cases i <;> simp [hx,hy])
  simpa [Fin.sum_univ_two,← Real.sqrt_mul hh,← Real.sqrt_mul (by positivity : 0 ≤ h+1)] using H

theorem actual_tower_prefix_extension (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k) (u : ℂ)
    {κ : Type} [Fintype κ] (L : FiniteBalancedHistoryLaw (r m) u κ) :
    ∃ (κ' : Type) (inst : Fintype κ'),∃ M : @FiniteBalancedHistoryLaw (m+h) (r (m+h)) u κ' inst,
      L.endpointVariance ≤ M.endpointVariance ∧
      Real.sqrt M.meanSquareCost ≤ Real.sqrt L.meanSquareCost+
        Real.sqrt ((h:ℝ)*(M.endpointVariance-L.endpointVariance)) := by
  induction h with
  | zero =>
    refine ⟨κ,inferInstance,L,le_rfl,?_⟩
    simp
  | succ h ih =>
    obtain ⟨κ',inst,M,hvarM,hcostM⟩ := ih (fun k hk => hstep k (by omega))
    letI : Fintype κ' := inst
    have hder : (fromRoots (r (m+h+1))).derivative=C (((m+h:ℕ):ℂ)+2)*fromRoots (r (m+h)) := by
      simpa only [fromRoots,complexRowProduct] using (hstep (m+h) (by omega)).1
    obtain ⟨N,hweights,hpaths,hvarN,henergy,hcostN⟩ := root_probability_extension
      (r (m+h+1)) (r (m+h)) u hder M
    have he0 : 0 ≤ edgeSquareEnergy (r (m+h+1)) M (rootKernel (r (m+h+1)) M) := by
      unfold edgeSquareEnergy
      apply Finset.sum_nonneg
      intro ij _
      exact mul_nonneg (mul_nonneg (M.nonneg ij.1)
        (DerivativeChain.rootProbability_nonneg _ _ _)) (sq_nonneg _)
    have hgain : M.endpointVariance ≤ N.endpointVariance := by rw [henergy] at he0; linarith
    refine ⟨κ' × (fromRoots (r (m+h+1))).roots.toFinset,inferInstance,N,hvarM.trans hgain,?_⟩
    have H := sqrt_suffix_merge (h:ℝ) (M.endpointVariance-L.endpointVariance)
      (N.endpointVariance-M.endpointVariance) (by positivity) (sub_nonneg.mpr hvarM) (sub_nonneg.mpr hgain)
    have hadd : (M.endpointVariance-L.endpointVariance)+(N.endpointVariance-M.endpointVariance)=
      N.endpointVariance-L.endpointVariance := by ring
    rw [hadd] at H
    push_cast
    linarith

theorem actual_tower_retained_prefix_path (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k) (u o : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ j,‖r (m+h) j-o‖ ≤ R)
    {κ : Type} [Fintype κ] (L : FiniteBalancedHistoryLaw (r m) u κ) :
    ∃ z : Fin (m+h+1) → ℂ,IsChain (r (m+h)) z ∧
      chainCost z ≤ Real.sqrt L.meanSquareCost+
        Real.sqrt ((h:ℝ)*(R^2-‖u-o‖^2-L.endpointVariance)) := by
  obtain ⟨κ',inst,M,hvar,hcost⟩ := actual_tower_prefix_extension r m h hstep u L
  letI : Fintype κ' := inst
  have hMdisk (i : κ') : ‖M.paths i (Fin.last (m+h))-o‖ ≤ R := by
    obtain ⟨j,hj⟩ := chain_endpoint_slot (r (m+h)) (M.paths i) (M.actual i)
    rw [hj]
    exact ha j
  have hbudget : M.endpointVariance ≤ R^2-‖u-o‖^2 :=
    finite_variance_disk M.weights (fun i => M.paths i (Fin.last (m+h))) M.nonneg M.total
      u o R hR M.balanced hMdisk
  obtain ⟨i,hi⟩ := finite_weighted_exists_le_mean M.weights (fun i => (chainCost (M.paths i))^2)
    M.nonneg M.total
  have hchoose : chainCost (M.paths i) ≤ Real.sqrt M.meanSquareCost := Real.le_sqrt_of_sq_le hi
  have hrad : Real.sqrt ((h:ℝ)*(M.endpointVariance-L.endpointVariance)) ≤
      Real.sqrt ((h:ℝ)*(R^2-‖u-o‖^2-L.endpointVariance)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hbudget _) (by positivity))
  exact ⟨M.paths i,M.actual i,hchoose.trans (hcost.trans (add_le_add (le_refl _) hrad))⟩


theorem actual_source_retained_prefix_bound (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ j,‖a j-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,∀ {κ : Type} [Fintype κ]
        (L : FiniteBalancedHistoryLaw (r m) (complexCentroid a) κ),
        ∃ z : Fin (n+1) → ℂ,IsChain a z ∧
          chainCost z ≤ Real.sqrt L.meanSquareCost+
            Real.sqrt (((n-m:ℕ):ℝ)*(R^2-‖complexCentroid a-o‖^2-L.endpointVariance)) := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  refine ⟨r,htop,hstep,?_⟩
  intro m hm κ inst L
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hm
  have H := actual_tower_retained_prefix_path r m h hstep (complexCentroid a) o R hR
    (by rw [htop]; exact ha) L
  simpa only [htop,Nat.add_sub_cancel_left] using H

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPhaseLock
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ j,‖a j-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,∀ {κ : Type} [Fintype κ]
        (L : FiniteBalancedHistoryLaw (r m) (complexCentroid a) κ),
        ∃ z : Fin (n+1) → ℂ,IsChain a z ∧
          chainCost z ≤ Real.sqrt L.meanSquareCost+
            Real.sqrt (((n-m:ℕ):ℝ)*(R^2-‖complexCentroid a-o‖^2-L.endpointVariance)) := by
  exact DerivativeChainPrefixLaws.actual_source_retained_prefix_bound n a o R hR ha
