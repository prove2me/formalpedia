-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_kappa_core_composition
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:08:43.988807+00:00
-- url     : https://prove2.me/submissions/3fda6840-0518-4b9f-84ac-f3600999835e

import Mathlib
import Definitions.hex_52.hex_b9.Def_DerivativeChainAnalytic_BalancedOptimization
import Definitions.hex_b2.hex_8f.Def_DerivativeChainAnalytic_BarycentricMoments
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_74.hex_dc.Def_DerivativeChainAnalytic_RootProbabilityExtension
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_76.hex_8f.Def_DerivativeChainContinuation_ComplexHistories
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Definitions.hex_eb.hex_1f.Def_DerivativeChain_root_probability
import Theorems.hex_91.hex_56.Thm_DerivativeChainContinuation_complexEndpointCost_attained
import Theorems.hex_51.hex_a7.Thm_DerivativeChainContinuation_complexRowHistoryCost_attained
import Theorems.hex_41.hex_e6.Thm_DerivativeChainContinuation_complex_tower_factor
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_c3.hex_f4.Thm_DerivativeChainPhaseLock_root_probability_extension
import Theorems.hex_33.hex_67.Thm_DerivativeChainPrefixLaws_bounded_fiber_concave_min_sparse
import Theorems.hex_3a.hex_5f.Thm_DerivativeChainPrefixLaws_extreme_nonnegative_fiber_support
import Theorems.hex_43.hex_91.Thm_DerivativeChainPrefixLaws_finite_linear_duality_of_min
import Theorems.hex_c1.hex_a5.Thm_DerivativeChainPrefixLaws_history_law_endpoint_weights
import Theorems.hex_2d.hex_f5.Thm_DerivativeChainPrefixLaws_kappa_nonneg
import Theorems.hex_af.hex_29.Thm_DerivativeChainPrefixLaws_linear_row_root_eq_centroid
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainExtremal
end DerivativeChainExtremal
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

theorem rootLawSquareCost_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : ∀ i,0 ≤ w i) : 0 ≤ rootLawSquareCost a w :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

theorem ratioValues_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) {q : ℝ}
    (hq : q ∈ ratioValues a) : 0 ≤ q := by
  obtain ⟨w,hw,hv,rfl⟩ := hq
  exact div_nonneg (rootLawSquareCost_nonneg a w hw.1) hv.le

theorem kappa_le_of_weights {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : BalancedWeights a (complexCentroid a) w) (hv : 0 < rootLawVariance a w)
    (K : ℝ) (hcost : rootLawSquareCost a w ≤ K*rootLawVariance a w) : kappa a ≤ K := by
  have hb : BddBelow (ratioValues a) := ⟨0,fun q hq => ratioValues_nonneg a hq⟩
  have hm : rootLawSquareCost a w/rootLawVariance a w ∈ ratioValues a := ⟨w,hw,hv,rfl⟩
  exact (csInf_le hb hm).trans ((div_le_iff₀ hv).2 hcost)

theorem kappa_of_collapsed {n : ℕ} (a : Fin (n+1) → ℂ)
    (ha : ∀ i,a i=complexCentroid a) : kappa a=0 := by
  have he : ratioValues a=∅ := by
    ext q
    constructor
    · rintro ⟨w,hw,hv,hq⟩
      simp [rootLawVariance,ha] at hv
    · intro hq
      cases hq
  rw [kappa,he,Real.sInf_empty]

theorem weighted_cost_difference {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (K : ℝ) :
    (∑ i,w i*((complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2))=
      rootLawSquareCost a w-K*rootLawVariance a w := by
  simp only [rootLawSquareCost,rootLawVariance,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bellman_objectives_bddBelow {n : ℕ} (a : Fin (n+1) → ℂ) (K : ℝ) :
    BddBelow {q | ∃ w : Fin (n+1) → ℝ, BalancedWeights a (complexCentroid a) w ∧
      q=rootLawSquareCost a w-K*rootLawVariance a w} := by
  classical
  let f : Fin (n+1) → ℝ := fun i => (complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f j,?_⟩
  rintro q ⟨w,hw,rfl⟩
  rw [← weighted_cost_difference]
  calc
    f j = ∑ i,w i*f j := by rw [← Finset.sum_mul,hw.2.1,one_mul]
    _ ≤ ∑ i,w i*f i := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) (hw.1 i))

theorem bellmanValue_nonpos_of_weights {n : ℕ} (a : Fin (n+1) → ℂ) (w : Fin (n+1) → ℝ)
    (hw : BalancedWeights a (complexCentroid a) w) (K : ℝ)
    (hcost : rootLawSquareCost a w ≤ K*rootLawVariance a w) : bellmanValue a K ≤ 0 := by
  have hm : rootLawSquareCost a w-K*rootLawVariance a w ∈
      {q | ∃ w : Fin (n+1) → ℝ, BalancedWeights a (complexCentroid a) w ∧
        q=rootLawSquareCost a w-K*rootLawVariance a w} := ⟨w,hw,rfl⟩
  exact (csInf_le (bellman_objectives_bddBelow a K) hm).trans (sub_nonpos.mpr hcost)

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
open scoped BigOperators
open DerivativeChainPrivate
universe v
namespace DerivativeChainFiniteHistory

theorem FiniteBalancedHistoryLaw.meanSquareCost_nonneg {n : ℕ} {a : Fin (n+1) → ℂ}
    {u : ℂ} {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ) :
    0 ≤ L.meanSquareCost := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (L.nonneg i) (sq_nonneg _)

theorem FiniteBalancedHistoryLaw.endpointVariance_nonneg {n : ℕ} {a : Fin (n+1) → ℂ}
    {u : ℂ} {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ) :
    0 ≤ L.endpointVariance := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (L.nonneg i) (sq_nonneg _)

end DerivativeChainFiniteHistory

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

theorem kappa_le_of_history_law {n : ℕ} {a : Fin (n+1) → ℂ} {u : ℂ}
    {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ)
    (hV : 0 < L.endpointVariance) (K : ℝ)
    (hcost : L.meanSquareCost ≤ K*L.endpointVariance) : kappa a ≤ K := by
  obtain ⟨W,hw,hvar,hC⟩ := history_law_endpoint_weights L
  apply kappa_le_of_weights a W hw (by rwa [hvar]) K
  rw [hvar]
  exact hC.trans hcost

theorem bellmanValue_nonpos_of_history_law {n : ℕ} {a : Fin (n+1) → ℂ} {u : ℂ}
    {κ : Type v} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ) (K : ℝ)
    (hcost : L.meanSquareCost ≤ K*L.endpointVariance) : bellmanValue a K ≤ 0 := by
  obtain ⟨W,hw,hvar,hC⟩ := history_law_endpoint_weights L
  apply bellmanValue_nonpos_of_weights a W hw K
  rw [hvar]
  exact hC.trans hcost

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
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem balanced_linear_min_three {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (c w0 : ι → ℝ) (hw0 : BalancedWeights a u w0) :
    ∃ p : ι → ℝ,BalancedWeights a u p ∧ Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧
      ∀ q : ι → ℝ,BalancedWeights a u q → (∑ i,p i*c i) ≤ ∑ i,q i*c i := by
  have he : {w : ι → ℝ | BalancedWeights a u w}=
      {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ balanceMap a w=(1,u)} := by
    ext w
    exact balancedWeights_iff_balanceMap a u w
  have hconc : ConcaveOn ℝ {w : ι → ℝ | BalancedWeights a u w} (costLinearMap c) := by
    refine ⟨balanced_weights_convex a u,?_⟩
    intro p hp q hq s t hs ht hst
    simp only [map_add,map_smul,le_refl]
  obtain ⟨p,hp,hmin⟩ := compact_concave_min_extreme {w : ι → ℝ | BalancedWeights a u w}
    (balanced_weights_isCompact a u) ⟨w0,hw0⟩ (costLinearMap c)
    (costLinearMap c).continuous_of_finiteDimensional hconc
  have hcard := extreme_nonnegative_fiber_support (balanceMap a) (1,u) p (by rwa [← he])
  have hdim : Module.finrank ℝ (ℝ × ℂ)=3 := by simp [Module.finrank_prod]
  exact ⟨p,hp.1,hdim ▸ hcard,fun q hq => hmin q hq⟩

theorem bellmanValue_attained_three_history_packet (n : ℕ) (a : Fin (n+1) → ℂ) (K : ℝ) :
    ∃ L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)),
      Fintype.card {i : Fin (n+1) // L.weights i ≠ 0} ≤ 3 ∧
      L.meanSquareCost-K*L.endpointVariance=bellmanValue a K ∧
      (∀ j,L.paths j (Fin.last n)=a j) ∧
      (∀ j,chainCost (L.paths j)=complexEndpointCost a (a j)) := by
  let c : Fin (n+1) → ℝ := fun i => (complexEndpointCost a (a i))^2-K*‖a i-complexCentroid a‖^2
  obtain ⟨p,hp,hcard,hmin⟩ := balanced_linear_min_three a (complexCentroid a) c
    (fun _ => (n+1:ℝ)⁻¹) (uniform_balanced_weights a)
  have hl : IsLeast {q : ℝ | ∃ w : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) w ∧
      q=rootLawSquareCost a w-K*rootLawVariance a w} (rootLawSquareCost a p-K*rootLawVariance a p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro q ⟨w,hw,rfl⟩
    rw [← weighted_cost_difference a p K,← weighted_cost_difference a w K]
    exact hmin w hw
  have hvalue : bellmanValue a K=rootLawSquareCost a p-K*rootLawVariance a p := hl.csInf_eq
  obtain ⟨L,hweights,hend,hcost,hms,hvar⟩ := balanced_endpoint_minimizing_packet a p hp
  refine ⟨L,?_,?_,hend,hcost⟩
  · simpa only [hweights] using hcard
  · rw [hms,hvar]
    exact hvalue.symm

theorem bellmanValue_nonpos_iff_three_history_packet (n : ℕ) (a : Fin (n+1) → ℂ) (K : ℝ) :
    bellmanValue a K ≤ 0 ↔
      ∃ L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)),
        Fintype.card {i : Fin (n+1) // L.weights i ≠ 0} ≤ 3 ∧
        L.meanSquareCost ≤ K*L.endpointVariance := by
  constructor
  · intro hF
    obtain ⟨L,hcard,hvalue,hend,hcost⟩ := bellmanValue_attained_three_history_packet n a K
    exact ⟨L,hcard,by linarith⟩
  · rintro ⟨L,hcard,hcost⟩
    exact bellmanValue_nonpos_of_history_law L K hcost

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

def NormalizedRootWeights {n : ℕ} (a : Fin (n+1) → ℂ) (μ : Fin (n+1) → ℝ) : Prop :=
  (∀ i,0 ≤ μ i) ∧ (∑ i,(μ i:ℂ)*(a i-complexCentroid a)=0) ∧
    (∑ i,μ i*‖a i-complexCentroid a‖^2=1)

theorem normalized_weights_of_balanced {n : ℕ} (a : Fin (n+1) → ℂ)
    (w : Fin (n+1) → ℝ) (hw : BalancedWeights a (complexCentroid a) w)
    (hD : 0<rootLawVariance a w) :
    NormalizedRootWeights a (fun i => w i/rootLawVariance a w) ∧
      (∑ i,(w i/rootLawVariance a w)*(complexEndpointCost a (a i))^2)=
        rootLawSquareCost a w/rootLawVariance a w := by
  have hs : (∑ i,(w i:ℂ))=1 := by simpa using congrArg (Complex.ofReal : ℝ → ℂ) hw.2.1
  have hm : (∑ i,(w i:ℂ)*(a i-complexCentroid a))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2.2,hs,one_mul,sub_self]
  refine ⟨⟨fun i => div_nonneg (hw.1 i) hD.le,?_,?_⟩,?_⟩
  · simp only [Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,hm,zero_div]
  · simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact div_self hD.ne'
  · simp only [div_mul_eq_mul_div,← Finset.sum_div,rootLawSquareCost]

theorem balanced_weights_of_normalized {n : ℕ} (a : Fin (n+1) → ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : NormalizedRootWeights a μ) :
    ∃ w : Fin (n+1) → ℝ,BalancedWeights a (complexCentroid a) w ∧
      0<rootLawVariance a w ∧
      rootLawSquareCost a w/rootLawVariance a w=∑ i,μ i*(complexEndpointCost a (a i))^2 := by
  have hne : ∃ i,μ i ≠ 0 := by
    by_contra H
    push_neg at H
    have HV := hμ.2.2
    simp [H] at HV
  obtain ⟨j,hj⟩ := hne
  let M := ∑ i,μ i
  have hM : 0<M := Finset.sum_pos' (fun i _ => hμ.1 i)
    ⟨j,Finset.mem_univ j,lt_of_le_of_ne (hμ.1 j) (Ne.symm hj)⟩
  let w : Fin (n+1) → ℝ := fun i => μ i/M
  have hmass : (∑ i,w i)=1 := by
    simp only [w,← Finset.sum_div]
    exact div_self hM.ne'
  have hmean : (∑ i,(μ i:ℂ)*a i)=(M:ℂ)*complexCentroid a := by
    have H := hμ.2.1
    have hCM : (∑ i,(μ i:ℂ))=(M:ℂ) := by simp only [M,Complex.ofReal_sum]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hCM] at H
    exact sub_eq_zero.mp H
  have hw : BalancedWeights a (complexCentroid a) w := by
    refine ⟨fun i => div_nonneg (hμ.1 i) hM.le,hmass,?_⟩
    simp only [w,Complex.ofReal_div,div_mul_eq_mul_div,← Finset.sum_div,hmean]
    have hcM : (M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    field_simp [hcM]
  have hvar : rootLawVariance a w=1/M := by
    simp only [rootLawVariance,w,div_mul_eq_mul_div,← Finset.sum_div,hμ.2.2]
  have hcost : rootLawSquareCost a w=(∑ i,μ i*(complexEndpointCost a (a i))^2)/M := by
    simp only [rootLawSquareCost,w,div_mul_eq_mul_div,← Finset.sum_div]
  refine ⟨w,hw,by rw [hvar]; exact one_div_pos.mpr hM,?_⟩
  rw [hcost,hvar]
  field_simp [hM.ne']

theorem kappa_eq_normalized_lp {n : ℕ} (a : Fin (n+1) → ℂ) :
    kappa a=sInf {q : ℝ | ∃ μ : Fin (n+1) → ℝ,NormalizedRootWeights a μ ∧
      q=∑ i,μ i*(complexEndpointCost a (a i))^2} := by
  unfold kappa
  congr 1
  ext q
  constructor
  · rintro ⟨w,hw,hD,rfl⟩
    obtain ⟨hμ,hcost⟩ := normalized_weights_of_balanced a w hw hD
    exact ⟨_,hμ,hcost.symm⟩
  · rintro ⟨μ,hμ,rfl⟩
    obtain ⟨w,hw,hD,hcost⟩ := balanced_weights_of_normalized a μ hμ
    exact ⟨w,hw,hD,hcost.symm⟩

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

theorem pair_linear_increment (y : (ℝ × ℂ) →ₗ[ℝ] ℝ) (u z : ℂ) :
    y (1,z)=y (1,u)+(z-u).re*y (0,1)+(z-u).im*y (0,Complex.I) := by
  have h : ((1:ℝ),z)=(1,u)+(z-u).re • (0,(1:ℂ))+(z-u).im • (0,Complex.I) := by
    apply Prod.ext
    · simp
    · change z=u+(z-u).re • (1:ℂ)+(z-u).im • Complex.I
      simp only [Complex.real_smul,mul_one]
      calc
        z = u+(z-u) := by ring
        _ = u+(((z-u).re:ℂ)+((z-u).im:ℂ)*Complex.I) :=
          congrArg (fun t : ℂ => u+t) (Complex.re_add_im (z-u)).symm
        _ = _ := by ring
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg y h

theorem balanced_affine_weak_dual {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (u : ℂ) (c w : ι → ℝ) (hw : BalancedWeights a u w)
    (τ α β : ℝ) (hdual : ∀ i,τ+α*(a i-u).re+β*(a i-u).im ≤ c i) :
    τ ≤ ∑ i,w i*c i := by
  have hmass : (∑ i,(w i:ℂ))=1 := by
    simpa using congrArg (Complex.ofReal : ℝ → ℂ) hw.2.1
  have hm : (∑ i,(w i:ℂ)*(a i-u))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2.2,hmass,one_mul,sub_self]
  have hr : (∑ i,w i*(a i-u).re)=0 := by
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re hm
  have hi : (∑ i,w i*(a i-u).im)=0 := by
    simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.zero_im] using congrArg Complex.im hm
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (hdual i) (hw.1 i))
  have he : (∑ i,w i*(τ+α*(a i-u).re+β*(a i-u).im))=τ := by
    calc
      _ = τ*(∑ i,w i)+α*(∑ i,w i*(a i-u).re)+β*(∑ i,w i*(a i-u).im) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hw.2.1,hr,hi]; ring
  rwa [he] at H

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

theorem real_complex_linear_coordinates (y : (ℝ × ℂ) →ₗ[ℝ] ℝ) (t : ℝ) (z : ℂ) :
    y (t,z)=t*y (1,0)+z.re*y (0,1)+z.im*y (0,Complex.I) := by
  have H := pair_linear_increment y 0 z
  have hsplit : ((1:ℝ),z)=(1,0)+(0,z) := by ext <;> simp
  rw [hsplit,map_add] at H
  simp only [sub_zero] at H
  have hz : y (0,z)=z.re*y (0,1)+z.im*y (0,Complex.I) := by linarith
  have htz : (t,z)=t • ((1:ℝ),(0:ℂ))+(0,z) := by ext <;> simp
  rw [htz,map_add,map_smul,hz]
  simp only [smul_eq_mul]
  ring

theorem normalized_moment_lp {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℂ) (r c : ι → ℝ) (hd : ∑ i,d i=0) (hr : ∀ i,0<r i) :
    ∃ (p : ι → ℝ) (τ α β : ℝ),(∀ i,0 ≤ p i) ∧ (∑ i,p i*r i=1) ∧
      (∑ i,(p i:ℂ)*d i=0) ∧ Fintype.card {i : ι // p i ≠ 0} ≤ 3 ∧
      (∀ q : ι → ℝ,(∀ i,0 ≤ q i) → (∑ i,q i*r i=1) →
        (∑ i,(q i:ℂ)*d i=0) → (∑ i,p i*c i) ≤ ∑ i,q i*c i) ∧
      τ=(∑ i,p i*c i) ∧ ∀ i,τ*r i+α*(d i).re+β*(d i).im ≤ c i := by
  classical
  let A : (ι → ℝ) →ₗ[ℝ] (ℝ × ℂ) :=
    (costLinearMap r).prod ((LinearMap.snd ℝ ℝ ℂ).comp (balanceMap d))
  let p0 : ι → ℝ := fun _ => (∑ i,r i)⁻¹
  have hsumpos : 0 < ∑ i,r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hpos (i : ι) : 0 < p0 i := inv_pos.mpr hsumpos
  have hA0 : A p0=(1,0) := by
    apply Prod.ext
    · change (∑ i,p0 i*r i)=1
      simp only [p0,← Finset.mul_sum,inv_mul_cancel₀ hsumpos.ne']
    · change (∑ i,(p0 i:ℂ)*d i)=0
      simp only [p0,← Finset.mul_sum,hd,mul_zero]
  have hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=(1,0) → ∀ i,w i ≤ 1/r i := by
    intro w hw hA i
    have hs : (∑ j,w j*r j)=1 := congrArg Prod.fst hA
    have H := Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hr j).le) (Finset.mem_univ i)
    rw [hs] at H
    exact (le_div_iff₀ (hr i)).2 H
  have hconv : Convex ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=(1,0)} := by
    intro p hp q hq s t hs ht hst
    refine ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i)) (mul_nonneg ht (hq.1 i)),?_⟩
    simp only [map_add,map_smul,hp.2,hq.2,← add_smul,hst,one_smul]
  have hconc : ConcaveOn ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=(1,0)} (costLinearMap c) := by
    refine ⟨hconv,?_⟩
    intro p hp q hq s t hs ht hst
    simp only [map_add,map_smul,le_refl]
  obtain ⟨p,hp,hAp,hcard,hmin⟩ := bounded_fiber_concave_min_sparse A (1,0) (fun i => 1/r i)
    p0 ⟨fun i => (hpos i).le,hA0⟩ hbound (costLinearMap c)
    (costLinearMap c).continuous_of_finiteDimensional hconc
  obtain ⟨y,hy,hyle⟩ := finite_linear_duality_of_min A (costLinearMap c) (1,0) p p0 hp hAp hA0 hpos hmin
  have hdim : Module.finrank ℝ (ℝ × ℂ)=3 := by simp [Module.finrank_prod]
  refine ⟨p,y (1,0),y (0,1),y (0,Complex.I),hp,congrArg Prod.fst hAp,
    congrArg Prod.snd hAp,hdim ▸ hcard,?_,hy,?_⟩
  · intro q hq hqr hqd
    exact hmin q hq (by apply Prod.ext <;> assumption)
  · intro i
    let e : ι → ℝ := fun j => if j=i then 1 else 0
    have H := hyle e (fun j => by dsimp [e]; split_ifs <;> norm_num)
    have heA : A e=(r i,d i) := by
      apply Prod.ext
      · simp [A,costLinearMap,e,ite_mul]
      · change (∑ j,(e j:ℂ)*d j)=d i
        have hew (j : ι) : (e j:ℂ)=(if j=i then 1 else 0) := by
          dsimp [e]
          split_ifs <;> simp
        simp_rw [hew]
        simp
    have heC : costLinearMap c e=c i := by simp [costLinearMap,e,ite_mul]
    rw [heA,heC,real_complex_linear_coordinates] at H
    nlinarith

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

theorem normalized_root_weak_dual {n : ℕ} (a : Fin (n+1) → ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : NormalizedRootWeights a μ) (τ α β : ℝ)
    (hdual : ∀ i,τ*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
      β*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2) :
    τ ≤ ∑ i,μ i*(complexEndpointCost a (a i))^2 := by
  have hre : (∑ i,μ i*(a i-complexCentroid a).re)=0 := by
    simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re hμ.2.1
  have him : (∑ i,μ i*(a i-complexCentroid a).im)=0 := by
    simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,Complex.zero_im] using congrArg Complex.im hμ.2.1
  have he : (∑ i,μ i*(τ*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
      β*(a i-complexCentroid a).im))=τ := by
    calc
      _ = τ*(∑ i,μ i*‖a i-complexCentroid a‖^2)+
          α*(∑ i,μ i*(a i-complexCentroid a).re)+β*(∑ i,μ i*(a i-complexCentroid a).im) := by
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = τ := by rw [hμ.2.2,hre,him]; ring
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1))))
    (fun i _ => mul_le_mul_of_nonneg_left (hdual i) (hμ.1 i))
  rwa [he] at H

theorem kappa_three_slot_primal_dual (n : ℕ) (a : Fin (n+1) → ℂ)
    (hsource : ∃ i,a i ≠ complexCentroid a) :
    ∃ (μ : Fin (n+1) → ℝ) (α β : ℝ),NormalizedRootWeights a μ ∧
      Fintype.card {i : Fin (n+1) // μ i ≠ 0} ≤ 3 ∧
      (∑ i,μ i*(complexEndpointCost a (a i))^2)=kappa a ∧
      (∀ i,kappa a*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
        β*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2) ∧
      ∀ τ A B : ℝ,(∀ i,τ*‖a i-complexCentroid a‖^2+A*(a i-complexCentroid a).re+
        B*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2) → τ ≤ kappa a := by
  classical
  let d : Fin (n+1) → ℂ := fun i => a i-complexCentroid a
  let J := {i : Fin (n+1) // d i ≠ 0}
  obtain ⟨i,hi⟩ := hsource
  letI : Nonempty J := ⟨⟨i,sub_ne_zero.mpr hi⟩⟩
  have hsum : (∑ i,d i)=0 := by
    have hN : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    simp only [d,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,complexCentroid]
    push_cast
    field_simp [hN]
    ring
  have hsumJ : (∑ j : J,d j.val)=0 := by
    have H := Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
      (fun j : J => d j.val) d
      (by intro k hk; by_contra hd; exact hk ⟨⟨k,hd⟩,rfl⟩) (fun _ => rfl)
    exact H.trans hsum
  obtain ⟨p,τ,α,β,hp,hnorm,hmean,hcard,hmin,hτ,hdual⟩ := normalized_moment_lp
    (fun j : J => d j.val) (fun j : J => ‖d j.val‖^2)
    (fun j : J => (complexEndpointCost a (a j.val))^2) hsumJ
    (fun j : J => sq_pos_of_ne_zero (norm_ne_zero_iff.mpr j.property))
  let μ : Fin (n+1) → ℝ := fun i => if h : d i ≠ 0 then p ⟨i,h⟩ else 0
  have hpush (f : Fin (n+1) → ℝ) : (∑ i,μ i*f i)=∑ j : J,p j*f j.val := by
    symm
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro k hk
      have hd : ¬d k ≠ 0 := fun h => hk ⟨⟨k,h⟩,rfl⟩
      simp [μ,hd]
    · intro j
      simp [μ,j.property]
  have hpushC (f : Fin (n+1) → ℂ) : (∑ i,(μ i:ℂ)*f i)=∑ j : J,(p j:ℂ)*f j.val := by
    symm
    apply Fintype.sum_of_injective (fun j : J => j.val) Subtype.val_injective
    · intro k hk
      have hd : ¬d k ≠ 0 := fun h => hk ⟨⟨k,h⟩,rfl⟩
      simp [μ,hd]
    · intro j
      simp [μ,j.property]
  have hμ : NormalizedRootWeights a μ := by
    refine ⟨?_,?_,?_⟩
    · intro i
      by_cases hd : d i ≠ 0
      · simpa only [μ,dif_pos hd] using hp ⟨i,hd⟩
      · simp only [μ,dif_neg hd]
        exact le_rfl
    · exact (hpushC d).trans hmean
    · exact (hpush (fun i => ‖d i‖^2)).trans hnorm
  have hμsupport (j : {i : Fin (n+1) // μ i ≠ 0}) : d j.val ≠ 0 := by
    by_contra hd
    exact j.property (by simp [μ,hd])
  let lift : {i : Fin (n+1) // μ i ≠ 0} → {j : J // p j ≠ 0} := fun i =>
    ⟨⟨i.val,hμsupport i⟩,by simpa only [μ,dif_pos (hμsupport i)] using i.property⟩
  have hlift : Function.Injective lift := by
    intro i j H
    apply Subtype.ext
    exact congrArg (fun k : {j : J // p j ≠ 0} => k.val.val) H
  have hμcard : Fintype.card {i : Fin (n+1) // μ i ≠ 0} ≤ 3 :=
    (Fintype.card_le_of_injective lift hlift).trans hcard
  have hdualFull : ∀ i,τ*‖a i-complexCentroid a‖^2+α*(a i-complexCentroid a).re+
      β*(a i-complexCentroid a).im ≤ (complexEndpointCost a (a i))^2 := by
    intro i
    by_cases hd : d i ≠ 0
    · exact hdual ⟨i,hd⟩
    · have hz : a i-complexCentroid a=0 := by simpa only [d] using not_not.mp hd
      simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Complex.zero_re,Complex.zero_im,zero_add]
      exact sq_nonneg _
  have hvalue : τ=(∑ i,μ i*(complexEndpointCost a (a i))^2) :=
    hτ.trans (hpush (fun i => (complexEndpointCost a (a i))^2)).symm
  have hleast : IsLeast {q : ℝ | ∃ ν : Fin (n+1) → ℝ,NormalizedRootWeights a ν ∧
      q=∑ i,ν i*(complexEndpointCost a (a i))^2} τ := by
    refine ⟨⟨μ,hμ,hvalue⟩,?_⟩
    rintro q ⟨ν,hν,rfl⟩
    exact normalized_root_weak_dual a ν hν τ α β hdualFull
  have hkappa : kappa a=τ := (kappa_eq_normalized_lp a).trans hleast.csInf_eq
  refine ⟨μ,α,β,hμ,hμcard,hvalue.symm.trans hkappa.symm,?_,?_⟩
  · simpa only [hkappa] using hdualFull
  · intro t A B hOther
    exact (normalized_root_weak_dual a μ hμ t A B hOther).trans_eq (hvalue.symm.trans hkappa.symm)

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem actual_complex_source_natDegree {n : ℕ} (a : Fin (n+1) → ℂ) :
    (fromRoots a).natDegree=n+1 := by
  simp only [fromRoots]
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))]
  simp

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DerivativeChainExtremal
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
open DerivativeChainFiniteHistory DerivativeChainPrefixLaws
open scoped BigOperators

theorem zero_chain_cost_constant {n : ℕ} (z : Fin (n+1) → ℂ) (hc : chainCost z=0) :
    ∀ i, z i=z 0 := by
  change (∑ i : Fin n, ‖z i.succ-z i.castSucc‖)=0 at hc
  have he (i : Fin n) : z i.succ=z i.castSucc := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : Fin n) _ => norm_nonneg (z j.succ-z j.castSucc))).mp hc i (Finset.mem_univ i)
  intro i
  exact Fin.induction rfl (fun j ih => (he j).trans ih) i

theorem constant_actual_chain_collapsed {n : ℕ} (a z : Fin (n+1) → ℂ) (u : ℂ)
    (hz : DerivativeChainPrivate.IsChain a z) (hconst : ∀ i, z i=u) : ∀ i, a i=u := by
  let p := fromRoots a
  have hp : p.Monic := monic_prod_X_sub_C a _
  have hdegree : p.natDegree=n+1 := actual_complex_source_natDegree a
  have hr (j : ℕ) (hj : j ≤ n) : (derivative^[j] p).IsRoot u := by
    change (derivative^[j] (fromRoots a)).eval u=0
    let i : Fin (n+1) := ⟨n-j,by omega⟩
    have hh := hz i
    rw [hconst i] at hh
    simpa only [row,i,show n+1-(n-j+1)=j by omega] using hh
  have hmult : n < p.rootMultiplicity u := lt_rootMultiplicity_of_isRoot_iterate_derivative hp.ne_zero hr
  have hdvd : (X-C u)^(n+1) ∣ p :=
    dvd_trans (pow_dvd_pow (X-C u) (by omega)) (p.pow_rootMultiplicity_dvd u)
  have heq : p=(X-C u)^(n+1) := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C u).pow (n+1)) hp hdvd (by rw [hdegree]; simp)
  intro i
  have hroot : p.eval (a i)=0 := by
    change (fromRoots a).eval (a i)=0
    simp only [fromRoots,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero_iff.mpr ⟨i,Finset.mem_univ i,sub_self _⟩
  rw [heq,eval_pow,eval_sub,eval_X,eval_C] at hroot
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hroot)

theorem actual_zero_cost_collapsed {n : ℕ} (a z : Fin (n+1) → ℂ)
    (hz : DerivativeChainPrivate.IsChain a z) (hc : chainCost z=0) : ∀ i, a i=z 0 :=
  constant_actual_chain_collapsed a z (z 0) hz (zero_chain_cost_constant z hc)

theorem positive_variance_of_noncollapsed_history_law {n : ℕ} {a : Fin (n+1) → ℂ}
    {u : ℂ} {κ : Type} [Fintype κ] (L : FiniteBalancedHistoryLaw a u κ)
    (hnon : ¬∀ i, a i=u) (K : ℝ) (hcost : L.meanSquareCost ≤ K*L.endpointVariance) :
    0 < L.endpointVariance := by
  by_contra h
  have hV : L.endpointVariance=0 := le_antisymm (le_of_not_gt h) L.endpointVariance_nonneg
  have hC : L.meanSquareCost=0 := by
    have hh := hcost
    rw [hV,mul_zero] at hh
    exact le_antisymm hh L.meanSquareCost_nonneg
  obtain ⟨i,hi⟩ : ∃ i, 0 < L.weights i := by
    by_contra hno
    push Not at hno
    have hs : (∑ i, L.weights i) ≤ 0 := Finset.sum_nonpos (fun i _ => hno i)
    rw [L.total] at hs
    norm_num at hs
  have hsingle : L.weights i*(chainCost (L.paths i))^2 ≤ L.meanSquareCost := by
    change L.weights i*(chainCost (L.paths i))^2 ≤ ∑ j, L.weights j*(chainCost (L.paths j))^2
    exact Finset.single_le_sum (f := fun j : κ => L.weights j*(chainCost (L.paths j))^2)
      (fun j _ => mul_nonneg (L.nonneg j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [hC] at hsingle
  have hc : chainCost (L.paths i)=0 := by
    by_contra hne
    have hpos := mul_pos hi (sq_pos_of_ne_zero hne)
    linarith
  apply hnon
  have hh := actual_zero_cost_collapsed a (L.paths i) (L.actual i) hc
  simpa only [L.start i] using hh

end DerivativeChainExtremal

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem collapsed_source_zero_history_law {n : ℕ} (a : Fin (n+1) → ℂ) (u : ℂ)
    (ha : ∀ i,a i=u) :
    ∃ L : FiniteBalancedHistoryLaw a u Unit,L.meanSquareCost=0 ∧ L.endpointVariance=0 := by
  have hp : fromRoots a=(X-C u)^(n+1) := by
    simp only [fromRoots,ha,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hm : (fromRoots a).rootMultiplicity u=n+1 := by rw [hp,rootMultiplicity_X_sub_C_pow]
  let z : Fin (n+1) → ℂ := fun _ => u
  have hz : IsChain a z := by
    intro i
    change (derivative^[n+1-(i.val+1)] (fromRoots a)).eval u=0
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [hm]; omega)
  let L : FiniteBalancedHistoryLaw a u Unit := {
    weights := fun _ => 1
    nonneg := fun _ => zero_le_one
    total := by simp
    paths := fun _ => z
    actual := fun _ => hz
    start := fun _ => rfl
    balanced := by simp [z] }
  refine ⟨L,?_,?_⟩
  · simp [FiniteBalancedHistoryLaw.meanSquareCost,L,z,chainCost]
  · simp [FiniteBalancedHistoryLaw.endpointVariance,L,z]

theorem kappa_le_iff_bellmanValue_nonpos_of_noncollapsed (n : ℕ) (a : Fin (n+1) → ℂ)
    (hnon : ¬∀ i,a i=complexCentroid a) (K : ℝ) :
    kappa a ≤ K ↔ bellmanValue a K ≤ 0 := by
  classical
  constructor
  · intro hK
    have hsource : ∃ i,a i ≠ complexCentroid a := not_forall.mp hnon
    obtain ⟨μ,α,β,hμ,hcard,hvalue,hdual,hmax⟩ := kappa_three_slot_primal_dual n a hsource
    obtain ⟨w,hw,hV,hratio⟩ := balanced_weights_of_normalized a μ hμ
    rw [hvalue] at hratio
    have hcost : rootLawSquareCost a w=kappa a*rootLawVariance a w := (div_eq_iff hV.ne').mp hratio
    apply bellmanValue_nonpos_of_weights a w hw K
    rw [hcost]
    exact mul_le_mul_of_nonneg_right hK hV.le
  · intro hF
    obtain ⟨L,hcard,hcost⟩ := (bellmanValue_nonpos_iff_three_history_packet n a K).mp hF
    have hV := DerivativeChainExtremal.positive_variance_of_noncollapsed_history_law L hnon K hcost
    exact kappa_le_of_history_law L hV K hcost

theorem kappa_le_iff_bellmanValue_nonpos (n : ℕ) (a : Fin (n+1) → ℂ) (K : ℝ) (hK : 0 ≤ K) :
    kappa a ≤ K ↔ bellmanValue a K ≤ 0 := by
  by_cases hcollapsed : ∀ i,a i=complexCentroid a
  · have hκ := kappa_of_collapsed a hcollapsed
    obtain ⟨L,hms,hvar⟩ := collapsed_source_zero_history_law a (complexCentroid a) hcollapsed
    have hF : bellmanValue a K ≤ 0 := bellmanValue_nonpos_of_history_law L K (by rw [hms,hvar,mul_zero])
    exact ⟨fun _ => hF,fun _ => by rw [hκ]; exact hK⟩
  exact kappa_le_iff_bellmanValue_nonpos_of_noncollapsed n a hcollapsed K


theorem bellmanValue_at_kappa_zero (n : ℕ) (a : Fin (n+1) → ℂ) : bellmanValue a (kappa a)=0 := by
  classical
  have hupper : bellmanValue a (kappa a) ≤ 0 :=
    (kappa_le_iff_bellmanValue_nonpos n a (kappa a) (kappa_nonneg a)).mp le_rfl
  apply le_antisymm hupper
  by_cases hcollapsed : ∀ i,a i=complexCentroid a
  · rw [kappa_of_collapsed a hcollapsed]
    unfold bellmanValue
    apply Real.sInf_nonneg
    rintro q ⟨w,hw,rfl⟩
    simpa only [zero_mul,sub_zero] using rootLawSquareCost_nonneg a w hw.1
  obtain ⟨μ,α,β,hμ,hcard,hvalue,hdual,hmax⟩ :=
    kappa_three_slot_primal_dual n a (not_forall.mp hcollapsed)
  unfold bellmanValue
  apply Real.sInf_nonneg
  rintro q ⟨w,hw,rfl⟩
  have hD (i : Fin (n+1)) : 0+α*(a i-complexCentroid a).re+β*(a i-complexCentroid a).im ≤
      (complexEndpointCost a (a i))^2-kappa a*‖a i-complexCentroid a‖^2 := by
    have H := hdual i
    linarith
  have H := balanced_affine_weak_dual a (complexCentroid a)
    (fun i => (complexEndpointCost a (a i))^2-kappa a*‖a i-complexCentroid a‖^2) w hw 0 α β hD
  rwa [weighted_cost_difference a w (kappa a)] at H

theorem kappa_attained_three_history_packet (n : ℕ) (a : Fin (n+1) → ℂ)
    (hnon : ¬∀ i,a i=complexCentroid a) :
    ∃ L : FiniteBalancedHistoryLaw a (complexCentroid a) (Fin (n+1)),
      Fintype.card {i : Fin (n+1) // L.weights i ≠ 0} ≤ 3 ∧
      0 < L.endpointVariance ∧ L.meanSquareCost=kappa a*L.endpointVariance ∧
      (∀ j,L.paths j (Fin.last n)=a j) ∧
      (∀ j,chainCost (L.paths j)=complexEndpointCost a (a j)) := by
  obtain ⟨L,hcard,hvalue,hend,hcost⟩ := bellmanValue_attained_three_history_packet n a (kappa a)
  rw [bellmanValue_at_kappa_zero] at hvalue
  have heq : L.meanSquareCost=kappa a*L.endpointVariance := sub_eq_zero.mp hvalue
  have hV := DerivativeChainExtremal.positive_variance_of_noncollapsed_history_law L hnon (kappa a) (le_of_eq heq)
  exact ⟨L,hcard,hV,heq,hend,hcost⟩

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

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
noncomputable section

theorem sqrt_composition_cauchy (K h V W : ℝ) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hV : 0 ≤ V) (hW : 0 ≤ W) :
    Real.sqrt (K*V)+Real.sqrt (h*W) ≤ Real.sqrt ((K+h)*(V+W)) := by
  have H := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
    (f := ![K,h]) (g := ![V,W])
    (by intro i; fin_cases i <;> simp [hK,hh]) (by intro i; fin_cases i <;> simp [hV,hW])
  simpa [Fin.sum_univ_two,← Real.sqrt_mul hK,← Real.sqrt_mul hh,
    ← Real.sqrt_mul (add_nonneg hK hh)] using H

theorem actual_prefix_square_composition (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k) (u : ℂ)
    {κ : Type} [Fintype κ] (L : FiniteBalancedHistoryLaw (r m) u κ)
    (K : ℝ) (hK : 0 ≤ K) (hcost : L.meanSquareCost ≤ K*L.endpointVariance) :
    ∃ (κ' : Type) (inst : Fintype κ'),∃ M : @FiniteBalancedHistoryLaw (m+h) (r (m+h)) u κ' inst,
      L.endpointVariance ≤ M.endpointVariance ∧ M.meanSquareCost ≤ (K+(h:ℝ))*M.endpointVariance := by
  obtain ⟨κ',inst,M,hvar,hRMS⟩ := actual_tower_prefix_extension r m h hstep u L
  letI : Fintype κ' := inst
  have hfirst := Real.sqrt_le_sqrt hcost
  have hC := sqrt_composition_cauchy K (h:ℝ) L.endpointVariance
    (M.endpointVariance-L.endpointVariance) hK (by positivity) L.endpointVariance_nonneg (sub_nonneg.mpr hvar)
  have htotal : L.endpointVariance+(M.endpointVariance-L.endpointVariance)=M.endpointVariance := by ring
  rw [htotal] at hC
  have hbound : Real.sqrt M.meanSquareCost ≤ Real.sqrt ((K+(h:ℝ))*M.endpointVariance) := by linarith
  have hsquare := (sq_le_sq₀ (Real.sqrt_nonneg M.meanSquareCost)
    (Real.sqrt_nonneg ((K+(h:ℝ))*M.endpointVariance))).2 hbound
  rw [Real.sq_sqrt M.meanSquareCost_nonneg,
    Real.sq_sqrt (mul_nonneg (add_nonneg hK (by positivity)) M.endpointVariance_nonneg)] at hsquare
  exact ⟨κ',inst,M,hvar,hsquare⟩

theorem actual_tower_kappa_composition (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k) :
    complexCentroid (r m)=complexCentroid (r (m+h)) ∧
      kappa (r (m+h)) ≤ kappa (r m)+(h:ℝ) := by
  have hcent : complexCentroid (r m)=complexCentroid (r (m+h)) :=
    (uniform_row_centroid r (m+h) hstep m (by omega)).trans
      (uniform_row_centroid r (m+h) hstep (m+h) le_rfl).symm
  refine ⟨hcent,?_⟩
  by_cases hfinal : ∀ i,r (m+h) i=complexCentroid (r (m+h))
  · rw [kappa_of_collapsed _ hfinal]
    exact add_nonneg (kappa_nonneg _) (Nat.cast_nonneg _)
  have hnon : ¬∀ i,r (m+h) i=complexCentroid (r m) := by simpa only [hcent] using hfinal
  by_cases hcore : ∀ i,r m i=complexCentroid (r m)
  · obtain ⟨L,hms,hV⟩ := collapsed_source_zero_history_law (r m) (complexCentroid (r m)) hcore
    obtain ⟨κ',inst,M,hgain,hcost⟩ := actual_prefix_square_composition r m h hstep
      (complexCentroid (r m)) L 0 le_rfl (by rw [hms,hV,mul_zero])
    letI : Fintype κ' := inst
    have hpos := DerivativeChainExtremal.positive_variance_of_noncollapsed_history_law M hnon
      (0+(h:ℝ)) hcost
    have H := kappa_le_of_history_law M hpos (h:ℝ) (by simpa only [zero_add] using hcost)
    simpa only [kappa_of_collapsed _ hcore,zero_add] using H
  obtain ⟨L,hcard,hV,hms,hend,hpoint⟩ := kappa_attained_three_history_packet m (r m) hcore
  obtain ⟨κ',inst,M,hgain,hcost⟩ := actual_prefix_square_composition r m h hstep
    (complexCentroid (r m)) L (kappa (r m)) (kappa_nonneg _) (le_of_eq hms)
  letI : Fintype κ' := inst
  exact kappa_le_of_history_law M (hV.trans_le hgain) (kappa (r m)+(h:ℝ)) hcost

theorem actual_tower_kappa_composition_of_collapsed_core (r : ComplexRootRows) (m h : ℕ)
    (hstep : ∀ k < m+h,UniformPolynomialStep r k)
    (hcore : ∀ i,r m i=complexCentroid (r m)) :
    complexCentroid (r m)=complexCentroid (r (m+h)) ∧ kappa (r (m+h)) ≤ (h:ℝ) := by
  obtain ⟨hcent,hbound⟩ := actual_tower_kappa_composition r m h hstep
  exact ⟨hcent,by simpa only [kappa_of_collapsed _ hcore,zero_add] using hbound⟩

theorem actual_source_kappa_core_composition (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k < n,UniformPolynomialStep r k) ∧
      ∀ m ≤ n,complexCentroid (r m)=complexCentroid a ∧
        kappa a ≤ kappa (r m)+((n-m:ℕ):ℝ) ∧
        ((∀ i,r m i=complexCentroid (r m)) → kappa a ≤ ((n-m:ℕ):ℝ)) := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  refine ⟨r,htop,hstep,?_⟩
  intro m hm
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨hcent,hbound⟩ := actual_tower_kappa_composition r m h hstep
  refine ⟨by simpa only [htop] using hcent,?_,?_⟩
  · simpa only [htop,Nat.add_sub_cancel_left] using hbound
  · intro hcore
    have H := (actual_tower_kappa_composition_of_collapsed_core r m h hstep hcore).2
    simpa only [htop,Nat.add_sub_cancel_left] using H

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainFiniteHistory
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k < n,UniformPolynomialStep r k) ∧
      ∀ m ≤ n,complexCentroid (r m)=complexCentroid a ∧
        kappa a ≤ kappa (r m)+((n-m:ℕ):ℝ) ∧
        ((∀ i,r m i=complexCentroid (r m)) → kappa a ≤ ((n-m:ℕ):ℝ)) := by
  exact DerivativeChainPrefixLaws.actual_source_kappa_core_composition n a
