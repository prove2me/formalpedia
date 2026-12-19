-- Prove2me | solution 1 for DerivativeChainPrefixLaws.actual_source_endpoint_bellman
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:05:41.674371+00:00
-- url     : https://prove2.me/submissions/903591cd-3ad2-4be8-ab96-e8eb04226cb3

import Mathlib
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_76.hex_8f.Def_DerivativeChainContinuation_ComplexHistories
import Definitions.hex_bb.hex_4c.Def_DerivativeChainContinuation_EndpointCost
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_91.hex_56.Thm_DerivativeChainContinuation_complexEndpointCost_attained
import Theorems.hex_51.hex_a7.Thm_DerivativeChainContinuation_complexRowHistoryCost_attained
import Theorems.hex_41.hex_e6.Thm_DerivativeChainContinuation_complex_tower_factor
import Theorems.hex_08.hex_3d.Thm_DerivativeChainContinuation_uniform_polynomial_tower
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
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
namespace DerivativeChainContinuation

theorem finiteEndpointCost_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (x : ι → ℂ) (v : ℂ) :
    ∃ i, finiteEndpointCost c x v = c i + ‖x i-v‖ := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => c i+‖x i-v‖) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · apply ciInf_le
    exact ⟨c i+‖x i-v‖, by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ j)⟩
  · exact le_ciInf fun j => hi j (Finset.mem_univ j)

theorem finiteEndpointCost_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (x : ι → ℂ) (v : ℂ) (i : ι) :
    finiteEndpointCost c x v ≤ c i+‖x i-v‖ := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun j => c j+‖x j-v‖) Finset.univ_nonempty
  apply ciInf_le
  exact ⟨c j+‖x j-v‖, by rintro _ ⟨k,rfl⟩; exact hj k (Finset.mem_univ k)⟩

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

theorem endpoint_cost_nonneg {n : ℕ} (a : Fin (n+1) → ℂ) (v : ℂ) :
    0 ≤ complexEndpointCost a v := by
  apply Real.sInf_nonneg
  rintro t ⟨z,hz,he,rfl⟩
  unfold chainCost
  positivity

theorem endpoint_cost_le_chain {n : ℕ} (a : Fin (n+1) → ℂ) (z : Fin (n+1) → ℂ)
    (hz : IsChain a z) : complexEndpointCost a (z (Fin.last n)) ≤ chainCost z := by
  unfold complexEndpointCost
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro t ⟨zz,hzz,he,rfl⟩
    unfold chainCost
    positivity
  · exact ⟨z,hz,rfl,rfl⟩

end
end DerivativeChainPrefixLaws

end

section
open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChain


theorem rootProbability_support {P : ℂ[X]} (hP : 0 < P.degree)
    (w : P.roots.toFinset) : P.eval (w : ℂ) = 0 := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  exact (Polynomial.mem_roots hP0).mp (Multiset.mem_toFinset.mp w.property)


end DerivativeChain



open scoped BigOperators Polynomial

noncomputable section

namespace DerivativeChainPrivate


end DerivativeChainPrivate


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
namespace DerivativeChainContinuation
open Polynomial DerivativeChainPrivate
open scoped BigOperators

theorem complex_chainCost_snoc {n : ℕ} (z : Fin (n+1) → ℂ) (v : ℂ) :
    chainCost (Fin.snoc z v)=chainCost z+‖v-z (Fin.last n)‖ := by
  change (∑ i : Fin (n+1), ‖(Fin.snoc z v : Fin (n+2) → ℂ) i.succ-(Fin.snoc z v : Fin (n+2) → ℂ) i.castSucc‖)=
    (∑ i : Fin n, ‖z i.succ-z i.castSucc‖)+‖v-z (Fin.last n)‖
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last]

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
open Polynomial DerivativeChainPrivate DerivativeChainFiniteHistory DerivativeChainContinuation
universe v
namespace DerivativeChainPhaseLock
noncomputable section

theorem prefix_root_lift {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hderiv : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (k : Fin (n+1)) :
    (row a (k.val+1)).eval (z k)=0 := by
  have hh := hz k
  simp only [row] at hh ⊢
  rw [show n+2-(k.val+1)=(n+1-(k.val+1))+1 by omega,
    Function.iterate_succ_apply,hderiv,iterate_derivative_C_mul,eval_mul,eval_C,hh,mul_zero]

end
end DerivativeChainPhaseLock

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_local_parent_history {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+1) → ℂ) (hz : IsChain b z) (j : (fromRoots a).roots.toFinset) :
    IsChain a (Fin.snoc z (j:ℂ)) := by
  have hP : 0<(fromRoots a).degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos]
    unfold fromRoots
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  intro k
  induction k using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_last,Fin.val_last,row,show n+2-(n+1+1)=0 by omega,
      Function.iterate_zero_apply] using DerivativeChain.rootProbability_support hP j
  | cast k =>
    simp only [Fin.snoc_castSucc,Fin.val_castSucc]
    exact prefix_root_lift a b hder z hz k

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem actual_history_init {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b)
    (z : Fin (n+2) → ℂ) (hz : IsChain a z) : IsChain b (Fin.init z) := by
  have hn : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  intro k
  have H := hz k.castSucc
  simp only [row,Fin.val_castSucc] at H ⊢
  rw [show n+2-(k.val+1)=(n+1-(k.val+1))+1 by omega,
    Function.iterate_succ_apply,hder,iterate_derivative_C_mul,eval_mul,eval_C] at H
  exact (mul_eq_zero.mp H).resolve_left hn

theorem singleton_endpoint_cost_zero (a : Fin 1 → ℂ) : complexEndpointCost a (a 0)=0 := by
  obtain ⟨z,hz,he⟩ := DerivativeChainPhaseLock.actual_chain_at_source_slot a 0
  have H := endpoint_cost_le_chain a z hz
  rw [he] at H
  have hc : chainCost z=0 := by simp [chainCost]
  exact le_antisymm (by simpa only [hc] using H) (endpoint_cost_nonneg a (a 0))

theorem actual_endpoint_bellman_recurrence {n : ℕ} (a : Fin (n+2) → ℂ) (b : Fin (n+1) → ℂ)
    (hder : (fromRoots a).derivative=C (n+2:ℂ)*fromRoots b) (j : Fin (n+2)) :
    complexEndpointCost a (a j)=finiteEndpointCost (fun i => complexEndpointCost b (b i)) b (a j) := by
  classical
  apply le_antisymm
  · obtain ⟨i,hmin⟩ := finiteEndpointCost_attained (fun i => complexEndpointCost b (b i)) b (a j)
    obtain ⟨z,hz,hend,hcost⟩ := complexEndpointCost_attained b (b i)
      (DerivativeChainPhaseLock.actual_chain_at_source_slot b i)
    have hroot : a j ∈ (fromRoots a).roots.toFinset := by
      have hp : fromRoots a ≠ 0 := (monic_prod_X_sub_C a Finset.univ).ne_zero
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hp).mpr
      change (fromRoots a).eval (a j)=0
      simp only [fromRoots,eval_prod,eval_sub,eval_X,eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    have hactual := actual_local_parent_history a b hder z hz ⟨a j,hroot⟩
    have H := endpoint_cost_le_chain a (Fin.snoc z (a j)) hactual
    rw [hmin]
    simpa only [Fin.snoc_last,complex_chainCost_snoc,hcost,hend,norm_sub_rev] using H
  · obtain ⟨z,hz,hend,hcost⟩ := complexEndpointCost_attained a (a j)
      (DerivativeChainPhaseLock.actual_chain_at_source_slot a j)
    have hzinit := actual_history_init a b hder z hz
    obtain ⟨i,hi⟩ := chain_endpoint_slot b (Fin.init z) hzinit
    have hc := endpoint_cost_le_chain b (Fin.init z) hzinit
    rw [hi] at hc
    have hsnoc : Fin.snoc (Fin.init z) (a j)=z := by rw [← hend,Fin.snoc_init_self]
    have hparent : chainCost z=chainCost (Fin.init z)+‖a j-b i‖ := by
      conv_lhs => rw [← hsnoc,complex_chainCost_snoc]
      rw [hi]
    calc
      _ ≤ complexEndpointCost b (b i)+‖b i-a j‖ := finiteEndpointCost_le _ _ _ i
      _ ≤ chainCost (Fin.init z)+‖b i-a j‖ := add_le_add hc le_rfl
      _ = chainCost z := by rw [hparent,norm_sub_rev]
      _ = _ := hcost

theorem actual_source_endpoint_bellman (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      r 0 0=complexCentroid a ∧ complexEndpointCost (r 0) (r 0 0)=0 ∧
      ∀ k<n,∀ j : Fin (k+2),complexEndpointCost (r (k+1)) (r (k+1) j)=
        finiteEndpointCost (fun i => complexEndpointCost (r k) (r k i)) (r k) (r (k+1) j) := by
  obtain ⟨r,htop,hstep⟩ := uniform_polynomial_tower n a
  have hc : r 0 0=complexCentroid a := by
    simpa only [htop] using (uniform_row_centroid r n hstep n le_rfl).symm
  refine ⟨r,htop,hstep,hc,singleton_endpoint_cost_zero (r 0),?_⟩
  intro k hk j
  apply actual_endpoint_bellman_recurrence
  simpa only [fromRoots,complexRowProduct,Nat.cast_add,Nat.cast_ofNat] using (hstep k hk).1

end
end DerivativeChainPrefixLaws

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem solution (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      r 0 0=complexCentroid a ∧ complexEndpointCost (r 0) (r 0 0)=0 ∧
      ∀ k<n,∀ j : Fin (k+2),complexEndpointCost (r (k+1)) (r (k+1) j)=
        finiteEndpointCost (fun i => complexEndpointCost (r k) (r k i)) (r k) (r (k+1) j) := by
  exact DerivativeChainPrefixLaws.actual_source_endpoint_bellman n a
