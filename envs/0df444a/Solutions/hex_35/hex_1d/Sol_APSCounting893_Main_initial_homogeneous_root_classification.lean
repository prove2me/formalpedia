-- Prove2me | solution 1 for APSCounting893.Main.initial_homogeneous_root_classification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:49:11.628771+00:00
-- url     : https://prove2.me/submissions/906212eb-b525-4eb2-b180-5835db7ec20c

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
import Theorems.hex_f4.hex_6a.Thm_APSCounting893_Main_initial_system_roots_all_extensions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_homogeneous_no_infinity_proof {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (z : Fin (n+1) → K)
    (hZero : ∀ i : Fin n,∏ k ∈ A i,
      (∑ j : Fin (n+1),(algebraMap ℚ K k)^j.val*z j)=0)
    (hLast : z (Fin.last n)=0) : z=0 := by
  classical
  have hSelect : ∀ i : Fin n,∃ k ∈ A i,
      (∑ j : Fin (n+1),(algebraMap ℚ K k)^j.val*z j)=0 := by
    intro i
    exact Finset.prod_eq_zero_iff.mp (hZero i)
  choose r hr hLinear using hSelect
  have hInj : Function.Injective (fun i=>algebraMap ℚ K (r i)) := by
    intro i j hij
    have heq : r i=r j:=(algebraMap ℚ K).injective hij
    by_contra hn
    exact (Finset.disjoint_left.mp (hA i j hn)) (hr i) (heq.symm ▸ hr j)
  let V:=Matrix.vandermonde (fun i=>algebraMap ℚ K (r i))
  let v : Fin n → K:=fun j=>z j.castSucc
  have hMul : V.mulVec v=0 := by
    funext i
    have hh:=hLinear i
    rw [Fin.sum_univ_castSucc] at hh
    simpa only [V,v,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,Fin.val_castSucc,
      hLast,mul_zero,add_zero,Pi.zero_apply] using hh
  have hDet : V.det≠0:=Matrix.det_vandermonde_ne_zero_iff.mpr hInj
  have hInv:=congrArg (fun u=>V⁻¹.mulVec u) hMul
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hDet),
    Matrix.one_mulVec,Matrix.mulVec_zero] at hInv
  funext j
  change z j=0
  exact Fin.lastCases hLast (fun i=>congrFun hInv i) j
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_eval {n : ℕ} (k : ℚ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (initialAffineLinearForm k)=k^n+∑ j : Fin n,x j*k^j.val := by
  simp only [initialAffineLinearForm,map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
lemma initialAffineSystemEquation_eval {n : ℕ} (A : Finset ℚ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (initialAffineSystemEquation A)=∏ k ∈ A,(k^n+∑ j : Fin n,x j*k^j.val) := by
  simp only [initialAffineSystemEquation,map_prod,initialAffineLinearForm_eval]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Polynomial
lemma initialSystem_rootPolynomial_degree {n : ℕ} (r : Fin n → ℚ) :
    (∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).natDegree=n := by
  simpa using Polynomial.natDegree_prod_X_sub_C (Finset.univ : Finset (Fin n)) r
lemma initialSystem_rootPolynomial_eval {n : ℕ} (r : Fin n → ℚ) (k : ℚ) :
    k^n+∑ j : Fin n,(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val*k^j.val=
      ∏ i : Fin n,(k-r i) := by
  let p : Polynomial ℚ:=∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))
  have hDeg : p.natDegree=n:=initialSystem_rootPolynomial_degree r
  have hMonic : p.Monic:=Polynomial.monic_prod_X_sub_C r Finset.univ
  have hTop : p.coeff n=1:=by rw [←hDeg];exact hMonic.coeff_natDegree
  have hEval:=Polynomial.eval_eq_sum_range (p:=p) k
  rw [hDeg,Finset.sum_range_succ,hTop,one_mul] at hEval
  have hSum : (∑ j : Fin n,p.coeff j.val*k^j.val)=∑ j ∈ Finset.range n,p.coeff j*k^j := by
    exact Fin.sum_univ_eq_sum_range (fun j=>p.coeff j*k^j) n
  change k^n+∑ j : Fin n,p.coeff j.val*k^j.val=_
  rw [hSum,add_comm,←hEval]
  simp only [p,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Polynomial
lemma initialSystem_selected_root {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    (r i)^n+∑ j : Fin n,(∏ k : Fin n,(Polynomial.X-Polynomial.C (r k))).coeff j.val*(r i)^j.val=0 := by
  rw [initialSystem_rootPolynomial_eval]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact sub_self _
lemma initialSystem_outside_nonzero {n : ℕ} (r : Fin n → ℚ) (k : ℚ) (hk : ∀ i,k≠r i) :
    k^n+∑ j : Fin n,(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val*k^j.val≠0 := by
  rw [initialSystem_rootPolynomial_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (hk i)
lemma initialSystem_block_equations {n : ℕ} (A : Fin n → Finset ℚ) (r : Fin n → ℚ)
    (hr : ∀ i,r i ∈ A i) :
    ∀ i : Fin n,∏ k ∈ A i,
      (k^n+∑ j : Fin n,(∏ l : Fin n,(Polynomial.X-Polynomial.C (r l))).coeff j.val*k^j.val)=0 := by
  intro i
  exact Finset.prod_eq_zero (hr i) (initialSystem_selected_root r i)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_eval_map {K : Type} [CommRing K] (f : ℚ →+* K) {n : ℕ}
    (k : ℚ) (x : Fin n → K) :
    MvPolynomial.eval x (MvPolynomial.map f (initialAffineLinearForm k))=
      (f k)^n+∑ j : Fin n,x j*(f k)^j.val := by
  simp only [initialAffineLinearForm,map_add,map_sum,map_mul,MvPolynomial.map_C,
    MvPolynomial.map_X,MvPolynomial.eval_C,MvPolynomial.eval_X,map_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
lemma initialAffineSystemEquation_eval_map {K : Type} [CommRing K] (f : ℚ →+* K) {n : ℕ}
    (A : Finset ℚ) (x : Fin n → K) :
    MvPolynomial.eval x (MvPolynomial.map f (initialAffineSystemEquation A))=
      ∏ k ∈ A,((f k)^n+∑ j : Fin n,x j*(f k)^j.val) := by
  simp only [initialAffineSystemEquation,map_prod,initialAffineLinearForm_eval_map]
lemma initialRootCoordinates_selected_baseChange {K : Type} [CommRing K] (f : ℚ →+* K) {n : ℕ}
    (r : Fin n → ℚ) (i : Fin n) :
    (f (r i))^n+∑ j : Fin n,f (initialRootCoordinates r j)*(f (r i))^j.val=0 := by
  have hh:=congrArg f (initialSystem_selected_root r i)
  simpa only [map_add,map_sum,map_mul,map_pow,map_zero,initialRootCoordinates] using hh
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_homogeneous_linear_scaling {K : Type} [CommRing K] (f : ℚ →+* K)
    {n : ℕ} (c : K) (x : Fin n → K) (k : ℚ) :
    (∑ j : Fin (n+1),(f k)^j.val*(Fin.lastCases c (fun i : Fin n=>c*x i) j))=
      c*MvPolynomial.eval x (MvPolynomial.map f (initialAffineLinearForm k)) := by
  rw [Fin.sum_univ_castSucc,initialAffineLinearForm_eval_map]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last]
  rw [mul_add,Finset.mul_sum,add_comm]
  congr 1
  · exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro j hj
    ring
lemma initial_homogeneous_system_scaling {K : Type} [CommRing K] (f : ℚ →+* K)
    {n : ℕ} (A : Finset ℚ) (c : K) (x : Fin n → K) :
    (∏ k ∈ A,(∑ j : Fin (n+1),(f k)^j.val*(Fin.lastCases c (fun i : Fin n=>c*x i) j)))=
      c^A.card*MvPolynomial.eval x (MvPolynomial.map f (initialAffineSystemEquation A)) := by
  simp only [initial_homogeneous_linear_scaling,Finset.prod_mul_distrib,Finset.prod_const,
    initialAffineSystemEquation,map_prod]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_homogeneous_root_classification_proof {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (z : Fin (n+1) → K) (hz : z≠0) :
    (∀ i : Fin n,∏ k ∈ A i,
      (∑ j : Fin (n+1),(algebraMap ℚ K k)^j.val*z j)=0) ↔
      ∃ (r : Fin n → ℚ) (c : K),(∀ i,r i ∈ A i) ∧ c≠0 ∧
        z=Fin.lastCases c (fun j : Fin n=>c*algebraMap ℚ K (initialRootCoordinates r j)) := by
  classical
  constructor
  · intro hZero
    have hc : z (Fin.last n)≠0:=fun h=>hz (initial_homogeneous_no_infinity_proof A hA z hZero h)
    let c:=z (Fin.last n)
    let x : Fin n → K:=fun j=>z j.castSucc/c
    have hLift : z=Fin.lastCases c (fun j : Fin n=>c*x j) := by
      funext j
      refine Fin.lastCases ?_ (fun i=>?_) j
      · simp only [Fin.lastCases_last,c]
      · simp only [Fin.lastCases_castSucc,x]
        exact (mul_div_cancel₀ _ hc).symm
    have hAffine : ∀ i : Fin n,MvPolynomial.eval x
        (MvPolynomial.map (algebraMap ℚ K) (initialAffineSystemEquation (A i)))=0 := by
      intro i
      have hh:=hZero i
      rw [hLift,initial_homogeneous_system_scaling] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hc)
    obtain ⟨r,hr,hx⟩:=(initial_system_roots_all_extensions (K:=K) A hA).1 x |>.mp hAffine
    refine ⟨r,c,hr,hc,?_⟩
    rw [hLift,hx]
  · rintro ⟨r,c,hr,hc,rfl⟩
    have hAffine := (initial_system_roots_all_extensions (K:=K) A hA).1
      (fun j=>algebraMap ℚ K (initialRootCoordinates r j)) |>.mpr ⟨r,hr,rfl⟩
    intro i
    rw [initial_homogeneous_system_scaling,hAffine i,mul_zero]
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (z : Fin (n+1) → K) (hz : z≠0) :
    (∀ i : Fin n,∏ k ∈ A i,
      (∑ j : Fin (n+1),(algebraMap ℚ K k)^j.val*z j)=0) ↔
      ∃ (r : Fin n → ℚ) (c : K),(∀ i,r i ∈ A i) ∧ c≠0 ∧
        z=Fin.lastCases c (fun j : Fin n=>c*algebraMap ℚ K (initialRootCoordinates r j)) := by
  exact initial_homogeneous_root_classification_proof A hA z hz
