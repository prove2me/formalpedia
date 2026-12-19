-- Prove2me | solution 1 for DerivativeChainPrefixLaws.universal_two_history_collinear_prefix_law
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:23:29.890859+00:00
-- url     : https://prove2.me/submissions/461ada7f-c9b1-4a80-bc3d-25cab3b5e838

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_b2.hex_8f.Def_DerivativeChainAnalytic_BarycentricMoments
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
import Definitions.hex_74.hex_dc.Def_DerivativeChainAnalytic_RootProbabilityExtension
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_76.hex_8f.Def_DerivativeChainContinuation_ComplexHistories
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
import Definitions.hex_4c.hex_da.Def_DerivativeChainContinuation_RealTransportGeneral
import Definitions.hex_96.hex_b4.Def_DerivativeChainContinuation_Sixth12TwoArithmeticDataPart1
import Definitions.hex_25.hex_9a.Def_DerivativeChainContinuation_Sixth12TwoArithmeticDataPart2
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_4a.hex_ee.Def_DerivativeChainGini_GiniCounterexample
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_91.hex_56.Thm_DerivativeChainContinuation_complexEndpointCost_attained
import Theorems.hex_51.hex_a7.Thm_DerivativeChainContinuation_complexRowHistoryCost_attained
import Theorems.hex_41.hex_e6.Thm_DerivativeChainContinuation_complex_tower_factor
import Theorems.hex_e6.hex_83.Thm_DerivativeChainContinuation_finite_weighted_variance
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_c3.hex_f4.Thm_DerivativeChainPhaseLock_root_probability_extension
import Theorems.hex_3a.hex_5f.Thm_DerivativeChainPrefixLaws_extreme_nonnegative_fiber_support
import Theorems.hex_af.hex_29.Thm_DerivativeChainPrefixLaws_linear_row_root_eq_centroid
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem complexCentroid_affine {n : ℕ} (a : Fin (n+1) → ℝ) (o c : ℂ) :
    complexCentroid (fun i => o+c*(a i : ℂ))=o+c*(realCentroid a : ℂ) := by
  have hn : (n+1 : ℂ)≠0 := by exact_mod_cast (show n+1≠0 by omega)
  simp [complexCentroid,realCentroid,Finset.sum_add_distrib,←Finset.mul_sum]
  field_simp

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem complex_rowHistory_actual (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (z : Fin (n+1) → ℂ)
    (hz : IsComplexRowHistory r z) :
    ∀ i, (derivative^[n-i.val] (complexRowProduct r n)).eval (z i)=0 := by
  intro i
  obtain ⟨c,hc,heq⟩ := complex_tower_factor r n hstep i.val (by omega)
  obtain ⟨j,hj⟩ := hz i
  rw [heq,eval_mul,eval_C,hj]
  have he : (complexRowProduct r i.val).eval (r i.val j)=0 := by
    simp only [complexRowProduct,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [he,mul_zero]
end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_balanced_weights {n : ℕ} (a : Fin (n+1) → ℂ) :
    BalancedWeights a (complexCentroid a) (fun _ => (n+1:ℝ)⁻¹) := by
  refine ⟨(fun _ => by positivity),?_,?_⟩
  · simp [show (n:ℝ)+1 ≠ 0 by positivity]
  · rw [← Finset.mul_sum]
    push_cast
    rw [complexCentroid]
    ring

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
namespace DerivativeChainPhaseLock
noncomputable section

theorem actual_chain_at_source_slot {n : ℕ} (a : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    ∃ z : Fin (n+1) → ℂ,IsChain a z ∧ z (Fin.last n)=a j := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  obtain ⟨z,hz,he,hcost⟩ := complexRowHistoryCost_attained r n (a j) ⟨j,by rw [htop]⟩
  refine ⟨z,?_,he⟩
  intro i
  have h := complex_rowHistory_actual r n hstep z hz i
  simpa only [row,complexRowProduct,htop,fromRoots,
    show n+1-(i.val+1)=n-i.val by omega] using h

end
end DerivativeChainPhaseLock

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
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem balanced_endpoint_minimizing_packet {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (hw : BalancedWeights a (complexCentroid a) w) :
    ∃ L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)),
      L.weights=w ∧ (∀ j,L.paths j (Fin.last n)=a j) ∧
      (∀ j,chainCost (L.paths j)=complexEndpointCost a (a j)) ∧
      L.meanSquareCost=rootLawSquareCost a w ∧ L.endpointVariance=rootLawVariance a w := by
  have hex (j : Fin (n+1)) : ∃ z : Fin (n+1) → ℂ,IsChain a z ∧ z (Fin.last n)=a j ∧
      chainCost z=complexEndpointCost a (a j) :=
    complexEndpointCost_attained a (a j) (DerivativeChainPhaseLock.actual_chain_at_source_slot a j)
  choose paths hactual hend hcost using hex
  let L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)) := {
    weights := w
    nonneg := hw.1
    total := hw.2.1
    paths := paths
    actual := hactual
    start := fun j => linear_row_root_eq_centroid a (paths j 0)
      (by simpa only [Fin.val_zero,zero_add] using hactual j 0)
    balanced := by simpa only [hend] using hw.2.2 }
  refine ⟨L,rfl,hend,hcost,?_,?_⟩
  · simp only [FiniteBalancedHistoryLaw.meanSquareCost,rootLawSquareCost,L,hcost]
  · simp only [FiniteBalancedHistoryLaw.endpointVariance,rootLawVariance,L,hend]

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

theorem compact_concave_min_extreme {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (hS : IsCompact S) (hne : S.Nonempty)
    (f : E → ℝ) (hcont : Continuous f) (hconc : ConcaveOn ℝ S f) :
    ∃ p ∈ Set.extremePoints ℝ S,∀ q ∈ S,f p ≤ f q := by
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  let T : Set E := {q ∈ S | f q=f p}
  have hT : IsCompact T := hS.inter_right (isClosed_eq hcont continuous_const)
  have hTe : IsExtreme ℝ S T := by
    refine ⟨fun _ h => h.1,?_⟩
    intro x hx y hy z hz hseg
    obtain ⟨a,b,ha,hb,hab,heq⟩ := hseg
    have H := hconc.2 hx hy ha.le hb.le hab
    rw [heq,hz.2] at H
    have hxlow : f p ≤ f x := hmin hx
    have hylow : f p ≤ f y := hmin hy
    have hnonneg := mul_nonneg hb.le (sub_nonneg.mpr hylow)
    have hmass : a*f p+b*f p=f p := by nlinarith [congrArg (fun t : ℝ => t*f p) hab]
    have hval : f x=f p := by
      simp only [smul_eq_mul] at H
      have hscaled : a*f x ≤ a*f p := by nlinarith
      exact le_antisymm ((mul_le_mul_iff_of_pos_left ha).mp hscaled) hxlow
    exact ⟨hx,hval⟩
  obtain ⟨q,hq⟩ := hT.extremePoints_nonempty ⟨p,hp,rfl⟩
  refine ⟨q,hTe.extremePoints_subset_extremePoints hq,?_⟩
  intro x hx
  rw [hq.1.2]
  exact hmin hx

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

theorem sqrt_concave_combination (x y a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*Real.sqrt x+b*Real.sqrt y ≤ Real.sqrt (a*x+b*y) := by
  have he : a*x+b*y-(a*Real.sqrt x+b*Real.sqrt y)^2=
      a*b*(Real.sqrt x-Real.sqrt y)^2 := by
    linear_combination -a*(Real.sq_sqrt hx)-b*(Real.sq_sqrt hy)-
      (a*(Real.sqrt x)^2+b*(Real.sqrt y)^2)*hab
  have H := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x-Real.sqrt y))
  exact Real.le_sqrt_of_sq_le (by linarith)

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

theorem retainedPrefixObjective_concave {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (c r : ι → ℝ) (S h : ℝ)
    (hc : ∀ i,0 ≤ c i) (hh : 0 ≤ h)
    (hbudget : ∀ w : ι → ℝ,BalancedWeights a u w → (∑ i,w i*r i) ≤ S) :
    ConcaveOn ℝ {w : ι → ℝ | BalancedWeights a u w} (retainedPrefixObjective c r S h) := by
  refine ⟨balanced_weights_convex a u,?_⟩
  intro p hp q hq s t hs ht hst
  have hpc : 0 ≤ ∑ i,p i*c i := Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (hc i))
  have hqc : 0 ≤ ∑ i,q i*c i := Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) (hc i))
  have H1 := sqrt_concave_combination (∑ i,p i*c i) (∑ i,q i*c i) s t hpc hqc hs ht hst
  have H2 := sqrt_concave_combination (h*(S-∑ i,p i*r i)) (h*(S-∑ i,q i*r i)) s t
    (mul_nonneg hh (sub_nonneg.mpr (hbudget p hp)))
    (mul_nonneg hh (sub_nonneg.mpr (hbudget q hq))) hs ht hst
  have hec : (∑ i,(s • p+t • q) i*c i)=s*(∑ i,p i*c i)+t*(∑ i,q i*c i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
      mul_assoc,Finset.mul_sum]
  have her : h*(S-∑ i,(s • p+t • q) i*r i)=
      s*(h*(S-∑ i,p i*r i))+t*(h*(S-∑ i,q i*r i)) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
      mul_assoc,← Finset.mul_sum]
    linear_combination -(h*S)*hst
  simp only [retainedPrefixObjective,smul_eq_mul,hec,her]
  linarith

theorem balanced_retained_prefix_min_three {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (c r : ι → ℝ) (S h : ℝ) (w0 : ι → ℝ)
    (hw0 : BalancedWeights a u w0) (hc : ∀ i,0 ≤ c i) (hh : 0 ≤ h)
    (hbudget : ∀ w : ι → ℝ,BalancedWeights a u w → (∑ i,w i*r i) ≤ S) :
    ∃ p : ι → ℝ,BalancedWeights a u p ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧
      ∀ q : ι → ℝ,BalancedWeights a u q →
        retainedPrefixObjective c r S h p ≤ retainedPrefixObjective c r S h q := by
  have he : {w : ι → ℝ | BalancedWeights a u w}=
      {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ balanceMap a w=(1,u)} := by
    ext w
    exact balancedWeights_iff_balanceMap a u w
  obtain ⟨p,hp,hmin⟩ := compact_concave_min_extreme {w : ι → ℝ | BalancedWeights a u w}
    (balanced_weights_isCompact a u) ⟨w0,hw0⟩ (retainedPrefixObjective c r S h)
    (by unfold retainedPrefixObjective; fun_prop)
    (retainedPrefixObjective_concave a u c r S h hc hh hbudget)
  have hcard := extreme_nonnegative_fiber_support (balanceMap a) (1,u) p (by rwa [← he])
  have hdim : Module.finrank ℝ (ℝ × ℂ)=3 := by
    simp [Module.finrank_prod]
  exact ⟨p,hp.1,hdim ▸ hcard,fun q hq => hmin q hq⟩


theorem source_retained_prefix_min_three (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R h : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ p : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) p ∧
      Fintype.card {i : Fin (n+1) // p i ≠ 0} ≤ 3 ∧
      ∀ q : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) q →
        retainedPrefixObjective (fun i => (complexEndpointCost a (a i))^2)
          (fun i => ‖a i-complexCentroid a‖^2) (R^2-‖complexCentroid a-o‖^2) h p ≤
        retainedPrefixObjective (fun i => (complexEndpointCost a (a i))^2)
          (fun i => ‖a i-complexCentroid a‖^2) (R^2-‖complexCentroid a-o‖^2) h q := by
  apply balanced_retained_prefix_min_three a (complexCentroid a)
    (fun i => (complexEndpointCost a (a i))^2) (fun i => ‖a i-complexCentroid a‖^2)
    (R^2-‖complexCentroid a-o‖^2) h (fun _ => (n+1:ℝ)⁻¹) (uniform_balanced_weights a)
    (fun i => sq_nonneg _) hh
  intro w hw
  exact finite_variance_disk w a hw.1 hw.2.1 (complexCentroid a) o R hR hw.2.2 ha

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_step_disk (r : ComplexRootRows) (k : ℕ) (hstep : UniformPolynomialStep r k)
    (o : ℂ) (R : ℝ) (ha : ∀ j,‖r (k+1) j-o‖ ≤ R) : ∀ i,‖r k i-o‖ ≤ R := by
  obtain ⟨hder,K,hK,hKs,hKm,hcol⟩ := hstep
  intro i
  have hsC : (∑ j,(K i j:ℂ))=1 := by
    simpa only [Complex.ofReal_sum,Complex.ofReal_one] using congrArg (Complex.ofReal : ℝ → ℂ) (hKs i)
  have hm : (∑ j,(K i j:ℂ)*(r (k+1) j-o))=r k i-o := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hKm,hsC,one_mul]
  calc
    _ = ‖∑ j,(K i j:ℂ)*(r (k+1) j-o)‖ := congrArg norm hm.symm
    _ ≤ ∑ j,‖(K i j:ℂ)*(r (k+1) j-o)‖ := norm_sum_le _ _
    _ = ∑ j,K i j*‖r (k+1) j-o‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK i j)]
    _ ≤ ∑ j,K i j*R := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ha j) (hK i j))
    _ = R := by rw [← Finset.sum_mul,hKs i,one_mul]

theorem uniform_tower_disk (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (o : ℂ) (R : ℝ)
    (ha : ∀ j,‖r n j-o‖ ≤ R) (m : ℕ) (hm : m ≤ n) : ∀ j,‖r m j-o‖ ≤ R := by
  exact Nat.decreasingInduction (motive := fun k _ => ∀ j,‖r k j-o‖ ≤ R)
    (fun k hk hparent => uniform_step_disk r k (hstep k hk) o R hparent) ha hm

theorem universal_three_history_prefix_law (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,complexCentroid (r m)=complexCentroid a ∧
        ∃ (p : Fin (m+1) → ℝ)
          (L : FiniteBalancedHistoryLaw (r m) (complexCentroid (r m)) (Fin (m+1)))
          (z : Fin (n+1) → ℂ),
          BalancedWeights (r m) (complexCentroid (r m)) p ∧
          Fintype.card {i : Fin (m+1) // p i ≠ 0} ≤ 3 ∧ L.weights=p ∧
          (∀ j,L.paths j (Fin.last m)=r m j) ∧
          (∀ j,chainCost (L.paths j)=complexEndpointCost (r m) (r m j)) ∧
          0 ≤ R^2-‖complexCentroid (r m)-o‖^2-rootLawVariance (r m) p ∧
          (∀ q : Fin (m+1) → ℝ,BalancedWeights (r m) (complexCentroid (r m)) q →
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) q) ∧
          IsChain a z ∧ chainCost z ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  refine ⟨r,htop,hstep,?_⟩
  intro m hm
  have hcent : complexCentroid (r m)=complexCentroid a := by
    rw [uniform_row_centroid r n hstep m hm,← htop,uniform_row_centroid r n hstep n le_rfl]
  have htopdisk : ∀ i,‖r n i-o‖ ≤ R := by rw [htop]; exact ha
  have hmdisk := uniform_tower_disk r n hstep o R htopdisk m hm
  obtain ⟨p,hp,hcard,hmin⟩ := source_retained_prefix_min_three m (r m) o R ((n-m:ℕ):ℝ)
    hR (by positivity) hmdisk
  obtain ⟨L,hweights,hend,hcost,hLcost,hLvar⟩ := balanced_endpoint_minimizing_packet (r m) p hp
  have hvariance : 0 ≤ R^2-‖complexCentroid (r m)-o‖^2-rootLawVariance (r m) p :=
    sub_nonneg.mpr (finite_variance_disk p (r m) hp.1 hp.2.1 (complexCentroid (r m)) o R hR hp.2.2 hmdisk)
  have hpath : ∃ z : Fin (n+1) → ℂ,IsChain a z ∧ chainCost z ≤
      retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
        (fun i => ‖r m i-complexCentroid (r m)‖^2)
        (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p := by
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hm
    have H := actual_tower_retained_prefix_path r m h hstep (complexCentroid (r m)) o R hR
      htopdisk L
    simpa only [htop,Nat.add_sub_cancel_left,hLcost,hLvar,rootLawSquareCost,rootLawVariance,
      retainedPrefixObjective] using H
  obtain ⟨z,hactual,hbound⟩ := hpath
  exact ⟨hcent,p,L,z,hp,hcard,hweights,hend,hcost,hvariance,hmin,hactual,hbound⟩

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

theorem complex_affine_weighted_sum {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (o c : ℂ) :
    (∑ i,(w i:ℂ)*(o+c*(x i:ℂ)))=((∑ i,w i : ℝ):ℂ)*o+c*((∑ i,w i*x i : ℝ):ℂ) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem balanced_weights_affine_real_iff {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (o c : ℂ) (t : ℝ) (hc : c ≠ 0) (w : ι → ℝ) :
    BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) w ↔
      (∀ i,0 ≤ w i) ∧ (∑ i,w i=1) ∧ (∑ i,w i*x i=t) := by
  constructor
  · rintro ⟨hw,hs,hm⟩
    refine ⟨hw,hs,?_⟩
    rw [complex_affine_weighted_sum,hs] at hm
    simp only [Complex.ofReal_one,one_mul] at hm
    exact Complex.ofReal_injective (mul_left_cancel₀ hc (add_left_cancel hm))
  · rintro ⟨hw,hs,hx⟩
    refine ⟨hw,hs,?_⟩
    rw [complex_affine_weighted_sum,hs,hx]
    simp

theorem collinear_retained_prefix_min_two {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (o c : ℂ) (t : ℝ) (hc : c ≠ 0) (cost radius : ι → ℝ) (S h : ℝ)
    (w0 : ι → ℝ) (hw0 : BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) w0)
    (hcost : ∀ i,0 ≤ cost i) (hh : 0 ≤ h)
    (hbudget : ∀ w : ι → ℝ,BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) w →
      (∑ i,w i*radius i) ≤ S) :
    ∃ p : ι → ℝ,BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) p ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ 2 ∧
      ∀ q : ι → ℝ,BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) q →
        retainedPrefixObjective cost radius S h p ≤ retainedPrefixObjective cost radius S h q := by
  let A := (costLinearMap (fun _ : ι => (1:ℝ))).prod (costLinearMap x)
  have he : {w : ι → ℝ | BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) w}=
      {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=(1,t)} := by
    ext w
    change BalancedWeights _ _ w ↔ (∀ i,0 ≤ w i) ∧ A w=(1,t)
    rw [balanced_weights_affine_real_iff x o c t hc]
    simp [A,costLinearMap]
  obtain ⟨p,hp,hmin⟩ := compact_concave_min_extreme
    {w : ι → ℝ | BalancedWeights (fun i => o+c*(x i:ℂ)) (o+c*(t:ℂ)) w}
    (balanced_weights_isCompact _ _) ⟨w0,hw0⟩ (retainedPrefixObjective cost radius S h)
    (by unfold retainedPrefixObjective; fun_prop)
    (retainedPrefixObjective_concave _ _ cost radius S h hcost hh hbudget)
  have H := extreme_nonnegative_fiber_support A (1,t) p (by rwa [← he])
  have hdim : Module.finrank ℝ (ℝ × ℝ)=2 := by simp [Module.finrank_prod]
  exact ⟨p,hp.1,hdim ▸ H,fun q hq => hmin q hq⟩


theorem source_collinear_retained_prefix_min_two (n : ℕ) (a : Fin (n+1) → ℂ)
    (hline : OnComplexLine a) (o : ℂ) (R h : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ p : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) p ∧
      Fintype.card {i : Fin (n+1) // p i ≠ 0} ≤ 2 ∧
      ∀ q : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) q →
        retainedPrefixObjective (fun i => (complexEndpointCost a (a i))^2)
          (fun i => ‖a i-complexCentroid a‖^2) (R^2-‖complexCentroid a-o‖^2) h p ≤
        retainedPrefixObjective (fun i => (complexEndpointCost a (a i))^2)
          (fun i => ‖a i-complexCentroid a‖^2) (R^2-‖complexCentroid a-o‖^2) h q := by
  obtain ⟨b,c,hc,x,hax⟩ := hline
  have heq : a=(fun i => b+c*(x i:ℂ)) := funext hax
  subst a
  have hcent := complexCentroid_affine x b c
  rw [hcent]
  apply collinear_retained_prefix_min_two x b c (realCentroid x) hc _ _ _ h
    (fun _ => (n+1:ℝ)⁻¹) (by simpa only [hcent] using uniform_balanced_weights (fun i => b+c*(x i:ℂ)))
    (fun i => sq_nonneg _) hh
  intro w hw
  exact finite_variance_disk w _ hw.1 hw.2.1 (b+c*(realCentroid x:ℂ)) o R hR hw.2.2 ha

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_step_affine_real (r : ComplexRootRows) (k : ℕ) (hstep : UniformPolynomialStep r k)
    (o c : ℂ) (x : Fin (k+2) → ℝ) (hx : ∀ i,r (k+1) i=o+c*(x i:ℂ)) :
    ∃ y : Fin (k+1) → ℝ,∀ i,r k i=o+c*(y i:ℂ) := by
  obtain ⟨hder,K,hK,hKs,hKm,hcol⟩ := hstep
  refine ⟨fun i => ∑ j,K i j*x j,?_⟩
  intro i
  calc
    r k i = ∑ j,(K i j:ℂ)*r (k+1) j := (hKm i).symm
    _ = ∑ j,(K i j:ℂ)*(o+c*(x j:ℂ)) := by simp only [hx]
    _ = o+c*((∑ j,K i j*x j : ℝ):ℂ) := by
      rw [complex_affine_weighted_sum,hKs i]
      simp

theorem uniform_tower_collinear (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n,UniformPolynomialStep r k) (hline : OnComplexLine (r n))
    (m : ℕ) (hm : m ≤ n) : OnComplexLine (r m) := by
  obtain ⟨o,c,hc,x,hx⟩ := hline
  have H : ∃ y : Fin (m+1) → ℝ,∀ i,r m i=o+c*(y i:ℂ) :=
    Nat.decreasingInduction
      (motive := fun k _ => ∃ y : Fin (k+1) → ℝ,∀ i,r k i=o+c*(y i:ℂ))
      (fun k hk hparent => by
        obtain ⟨y,hy⟩ := hparent
        exact uniform_step_affine_real r k (hstep k hk) o c y hy) ⟨x,hx⟩ hm
  obtain ⟨y,hy⟩ := H
  exact ⟨o,c,hc,y,hy⟩


theorem universal_two_history_collinear_prefix_law (n : ℕ) (a : Fin (n+1) → ℂ)
    (hline : OnComplexLine a) (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,complexCentroid (r m)=complexCentroid a ∧
        ∃ (p : Fin (m+1) → ℝ)
          (L : FiniteBalancedHistoryLaw (r m) (complexCentroid (r m)) (Fin (m+1)))
          (z : Fin (n+1) → ℂ),
          BalancedWeights (r m) (complexCentroid (r m)) p ∧
          Fintype.card {i : Fin (m+1) // p i ≠ 0} ≤ 2 ∧ L.weights=p ∧
          (∀ j,L.paths j (Fin.last m)=r m j) ∧
          (∀ j,chainCost (L.paths j)=complexEndpointCost (r m) (r m j)) ∧
          0 ≤ R^2-‖complexCentroid (r m)-o‖^2-rootLawVariance (r m) p ∧
          (∀ q : Fin (m+1) → ℝ,BalancedWeights (r m) (complexCentroid (r m)) q →
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) q) ∧
          IsChain a z ∧ chainCost z ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p := by
  obtain ⟨r,htop,hstep,hthree⟩ := universal_three_history_prefix_law n a o R hR ha
  refine ⟨r,htop,hstep,?_⟩
  intro m hm
  obtain ⟨hcent,p,L,z,hp,hpCard,hweights,hend,hcost,hvar,hminp,hactual,hbound⟩ := hthree m hm
  have htopline : OnComplexLine (r n) := by rw [htop]; exact hline
  have hmline := uniform_tower_collinear r n hstep htopline m hm
  have htopdisk : ∀ i,‖r n i-o‖ ≤ R := by rw [htop]; exact ha
  have hmdisk := uniform_tower_disk r n hstep o R htopdisk m hm
  obtain ⟨q,hq,hqCard,hminq⟩ := source_collinear_retained_prefix_min_two m (r m) hmline o R
    ((n-m:ℕ):ℝ) hR (by positivity) hmdisk
  obtain ⟨Q,hQweights,hQend,hQcost,hQms,hQvar⟩ := balanced_endpoint_minimizing_packet (r m) q hq
  have hqreserve : 0 ≤ R^2-‖complexCentroid (r m)-o‖^2-rootLawVariance (r m) q :=
    sub_nonneg.mpr (finite_variance_disk q (r m) hq.1 hq.2.1 (complexCentroid (r m)) o R hR hq.2.2 hmdisk)
  exact ⟨hcent,q,Q,z,hq,hqCard,hQweights,hQend,hQcost,hqreserve,hminq,hactual,
    hbound.trans (hminp q hq)⟩

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ)
    (hline : OnComplexLine a) (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,complexCentroid (r m)=complexCentroid a ∧
        ∃ (p : Fin (m+1) → ℝ)
          (L : FiniteBalancedHistoryLaw (r m) (complexCentroid (r m)) (Fin (m+1)))
          (z : Fin (n+1) → ℂ),
          BalancedWeights (r m) (complexCentroid (r m)) p ∧
          Fintype.card {i : Fin (m+1) // p i ≠ 0} ≤ 2 ∧ L.weights=p ∧
          (∀ j,L.paths j (Fin.last m)=r m j) ∧
          (∀ j,chainCost (L.paths j)=complexEndpointCost (r m) (r m j)) ∧
          0 ≤ R^2-‖complexCentroid (r m)-o‖^2-rootLawVariance (r m) p ∧
          (∀ q : Fin (m+1) → ℝ,BalancedWeights (r m) (complexCentroid (r m)) q →
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) q) ∧
          IsChain a z ∧ chainCost z ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p := by
  exact DerivativeChainPrefixLaws.universal_two_history_collinear_prefix_law n a hline o R hR ha
