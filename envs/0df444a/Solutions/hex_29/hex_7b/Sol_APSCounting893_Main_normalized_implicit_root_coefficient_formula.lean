-- Prove2me | solution 1 for APSCounting893.Main.normalized_implicit_root_coefficient_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:12:35.717473+00:00
-- url     : https://prove2.me/submissions/fa188398-1425-424f-86f9-537f43a34574

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic
import Theorems.hex_8a.hex_65.Thm_APSCounting893_Main_formal_implicit_finite_coefficient_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
def HasCoefficientWeightFloor {K σ : Type} [CommSemiring K] (w : σ → ℕ)
    (p : MvPolynomial σ K) (d : ℕ) : Prop :=
  ∀ e ∈ p.support,d ≤ Finsupp.weight w e
lemma HasCoefficientWeightFloor.zero_bound {K σ : Type} [CommSemiring K] (w : σ → ℕ)
    (p : MvPolynomial σ K) : HasCoefficientWeightFloor w p 0 := by
  intro e he
  exact Nat.zero_le _
lemma HasCoefficientWeightFloor.mul {K σ : Type} [CommSemiring K] {w : σ → ℕ}
    {p q : MvPolynomial σ K} {a b : ℕ}
    (hp : HasCoefficientWeightFloor w p a) (hq : HasCoefficientWeightFloor w q b) :
    HasCoefficientWeightFloor w (p*q) (a+b) := by
  classical
  intro e he
  by_contra hn
  have hz : (p*q).coeff e=0 := by
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    by_cases hu : p.coeff u=0
    · simp only [hu,zero_mul]
    by_cases hv : q.coeff v=0
    · simp only [hv,mul_zero]
    have hA:=hp u (MvPolynomial.mem_support_iff.mpr hu)
    have hB:=hq v (MvPolynomial.mem_support_iff.mpr hv)
    have hEq : u+v=e := Finset.mem_antidiagonal.mp huv
    have hh:=Nat.add_le_add hA hB
    rw [←map_add,hEq] at hh
    exact (hn hh).elim
  exact MvPolynomial.mem_support_iff.mp he hz
lemma HasCoefficientWeightFloor.pow {K σ : Type} [CommSemiring K] {w : σ → ℕ}
    {p : MvPolynomial σ K} {a : ℕ} (hp : HasCoefficientWeightFloor w p a) (k : ℕ) :
    HasCoefficientWeightFloor w (p^k) (a*k) := by
  induction k with
  | zero=>simpa using HasCoefficientWeightFloor.zero_bound w (1 : MvPolynomial σ K)
  | succ k ih=>simpa only [pow_succ,Nat.mul_succ] using ih.mul hp
lemma HasCoefficientWeightFloor.prod {K σ ι : Type} [CommSemiring K] {w : σ → ℕ}
    (s : Finset ι) (P : ι → MvPolynomial σ K) (a : ι → ℕ)
    (h : ∀ i ∈ s,HasCoefficientWeightFloor w (P i) (a i)) :
    HasCoefficientWeightFloor w (∏ i ∈ s,P i) (∑ i ∈ s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using HasCoefficientWeightFloor.zero_bound w (1 : MvPolynomial σ K)
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
lemma HasCoefficientWeightFloor.X {K σ : Type} [CommSemiring K] (w : σ → ℕ) (i : σ) :
    HasCoefficientWeightFloor w (MvPolynomial.X i : MvPolynomial σ K) (w i) := by
  classical
  intro e he
  have hz : Finsupp.single i 1=e := by
    by_contra hn
    have hh:=MvPolynomial.mem_support_iff.mp he
    exact hh (by simp only [MvPolynomial.coeff_X,if_neg hn])
  rw [←hz,Finsupp.weight_single]
  simp
lemma HasCoefficientWeightFloor.coeff_eq_zero {K σ : Type} [CommSemiring K] {w : σ → ℕ}
    {p : MvPolynomial σ K} {a : ℕ} (hp : HasCoefficientWeightFloor w p a)
    (e : σ →₀ ℕ) (he : Finsupp.weight w e < a) : p.coeff e=0 := by
  by_contra hn
  exact (Nat.not_le_of_gt he) (hp e (MvPolynomial.mem_support_iff.mpr hn))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def weightedParameterScale {R σ : Type} [CommRing R] (w : σ → ℕ) :
    MvPolynomial σ R →+* MvPolynomial σ (Polynomial R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (fun i=>MvPolynomial.C (Polynomial.X^(w i))*MvPolynomial.X i)
lemma weightedParameterScale_monomial {R σ : Type} [CommRing R] [Fintype σ]
    (w : σ → ℕ) (e : σ →₀ ℕ) (a : R) :
    weightedParameterScale w (MvPolynomial.monomial e a)=
      MvPolynomial.monomial e (Polynomial.C a*Polynomial.X^(Finsupp.weight w e)) := by
  classical
  rw [weightedParameterScale,MvPolynomial.eval₂Hom_monomial,MvPolynomial.monomial_eq]
  rw [e.prod_fintype (fun i k=>(MvPolynomial.C (Polynomial.X^(w i))*MvPolynomial.X i)^k) (by simp)]
  rw [e.prod_fintype (fun i k=>(MvPolynomial.X i : MvPolynomial σ (Polynomial R))^k) (by simp)]
  simp only [RingHom.comp_apply,mul_pow,←map_pow,←pow_mul,Finset.prod_mul_distrib]
  rw [←map_prod,Finset.prod_pow_eq_pow_sum]
  have hWt : (∑ i : σ,w i*e i)=Finsupp.weight w e := by
    rw [Finsupp.weight_eq_sum]
    simp only [smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  rw [hWt,map_mul,mul_assoc]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def weightedParameterQuotient {R σ : Type} [CommRing R]
    (w : σ → ℕ) (p : MvPolynomial σ R) (d : ℕ) : MvPolynomial σ (Polynomial R) :=
  ∑ e ∈ p.support,MvPolynomial.monomial e (Polynomial.C (p.coeff e)*Polynomial.X^(Finsupp.weight w e-d))
lemma weightedParameterScale_factor {R σ : Type} [CommRing R] [Fintype σ]
    (w : σ → ℕ) (p : MvPolynomial σ R) (d : ℕ)
    (hp : HasCoefficientWeightFloor w p d) :
    weightedParameterScale w p=
      MvPolynomial.C (Polynomial.X^d)*weightedParameterQuotient w p d := by
  classical
  conv_lhs=>rw [MvPolynomial.as_sum p]
  simp only [map_sum,weightedParameterScale_monomial,weightedParameterQuotient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [MvPolynomial.C_mul_monomial]
  congr 1
  have hE:=hp e he
  rw [mul_left_comm,←pow_add,Nat.add_sub_of_le hE]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicitCoefficient_target_weight {n : ℕ} (N : ℕ) (b : Fin n →₀ ℕ) :
    Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1))
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=2*N+b.sum (fun _ k=>k) := by
  classical
  rw [map_add,Finsupp.weight_single]
  simp only [Fin.cases_zero,smul_eq_mul]
  have hh : Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) (b.mapDomain Fin.succ)=b.sum (fun _ k=>k) := by
    rw [Finsupp.weight_apply,Finsupp.sum_mapDomain_index_inj (Fin.succ_injective n)]
    simp only [Fin.cases_succ,smul_eq_mul,mul_one]
  rw [hh,Nat.mul_comm N 2]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicit_coefficient_cutoff_proof {K : Type} [CommSemiring K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hP : ∀ j e,e ∈ (P j).support →
      2 ≤ Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N < b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  classical
  let w : Fin (n+1) → ℕ:=Fin.cases 2 (fun _=>1)
  have hProd : HasCoefficientWeightFloor w (∏ j : Fin n,(P j)^(b j))
      (2*b.sum (fun _ k=>k)) := by
    have hh:=HasCoefficientWeightFloor.prod Finset.univ (fun j=>(P j)^(b j))
      (fun j=>2*b j) (fun j _=>(show HasCoefficientWeightFloor w (P j) 2 from hP j).pow (b j))
    rw [b.sum_fintype (fun _ k=>k) (fun _=>rfl),Finset.mul_sum]
    exact hh
  have hX : HasCoefficientWeightFloor w (MvPolynomial.X i.succ : MvPolynomial (Fin (n+1)) K) 1 := by
    simpa only [w,Fin.cases_succ] using HasCoefficientWeightFloor.X (K:=K) w i.succ
  have hFull : HasCoefficientWeightFloor w
      (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta) (1+2*b.sum (fun _ k=>k)) := by
    simpa only [add_zero] using (hX.mul hProd).mul (HasCoefficientWeightFloor.zero_bound w Delta)
  apply hFull.coeff_eq_zero
  change Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1))
    (Finsupp.single 0 N+b.mapDomain Fin.succ) < 1+2*b.sum (fun _ k=>k)
  rw [implicitCoefficient_target_weight]
  omega
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicitCoefficient_weight_floor_of_normalized {K : Type} [CommSemiring K] {n : ℕ}
    (P : MvPolynomial (Fin (n+1)) K) (hZero : P.coeff 0=0)
    (hLinear : ∀ i : Fin n,P.coeff (Finsupp.single i.succ 1)=0) :
    HasCoefficientWeightFloor (Fin.cases 2 (fun _ : Fin n=>1)) P 2 := by
  classical
  intro e he
  by_contra hn
  have hWt : Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e < 2 := by omega
  have hDeg : e.sum (fun _ k=>k) ≤ Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e := by
    rw [Finsupp.weight_eq_sum,e.sum_fintype (fun _ k=>k) (fun _=>rfl)]
    apply Finset.sum_le_sum
    intro i hi
    have hOne : 1 ≤ Fin.cases 2 (fun _ : Fin n=>1) i := by
      refine Fin.cases (by simp) (fun j=>by simp) i
    simpa only [smul_eq_mul,mul_one] using Nat.mul_le_mul_left (e i) hOne
  have hCases : e.sum (fun _ k=>k)=0 ∨ e.sum (fun _ k=>k)=1 := by omega
  rcases hCases with h0|h1
  · have hz : e=0 := (Finsupp.degree_eq_zero_iff e).mp h0
    subst e
    exact MvPolynomial.mem_support_iff.mp he hZero
  · obtain ⟨k,rfl⟩:=(Finsupp.sum_eq_one_iff e).mp h1
    revert hWt he
    refine Fin.cases ?_ (fun i=>?_) k
    · intro he hWt
      simp only [Finsupp.weight_single,Fin.cases_zero,one_smul] at hWt
      omega
    · intro he hWt
      exact MvPolynomial.mem_support_iff.mp he (hLinear i)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def weightedDropFirst {R : Type} [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n+1)) (Polynomial R) →+* MvPolynomial (Fin n) (Polynomial R) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 1 MvPolynomial.X)
noncomputable def weightedAffineScale {R : Type} [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n+1)) R →+* MvPolynomial (Fin n) (Polynomial R) :=
  (weightedDropFirst n).comp (weightedParameterScale (Fin.cases 2 (fun _ : Fin n=>1)))
lemma weightedAffineScale_C {R : Type} [CommRing R] (n : ℕ) (a : R) :
    weightedAffineScale n (MvPolynomial.C a)=MvPolynomial.C (Polynomial.C a) := by
  simp [weightedAffineScale,weightedDropFirst,weightedParameterScale]
lemma weightedAffineScale_parameter {R : Type} [CommRing R] (n : ℕ) :
    weightedAffineScale n (MvPolynomial.X 0)=MvPolynomial.C (Polynomial.X^2 : Polynomial R) := by
  simp [weightedAffineScale,weightedDropFirst,weightedParameterScale]
lemma weightedAffineScale_coordinate {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    weightedAffineScale n (MvPolynomial.X i.succ)=
      MvPolynomial.C (Polynomial.X : Polynomial R)*MvPolynomial.X i := by
  simp [weightedAffineScale,weightedDropFirst,weightedParameterScale]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalizedRemainderWeightFloor {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (hZero : p.coeff 0=0)
    (hLinear : ∀ i : Fin n,p.coeff (Finsupp.single i.succ 1)=0) :
    HasCoefficientWeightFloor (Fin.cases 2 (fun _ : Fin n=>1)) p 2 := by
  exact implicitCoefficient_weight_floor_of_normalized (K:=R) (n:=n) p hZero hLinear
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma weightedAffineScale_normalized_remainder {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (hZero : p.coeff 0=0)
    (hLinear : ∀ i : Fin n,p.coeff (Finsupp.single i.succ 1)=0) :
    ∃ q : MvPolynomial (Fin n) (Polynomial R),
      weightedAffineScale n p=MvPolynomial.C (Polynomial.X^2)*q := by
  let w : Fin (n+1) → ℕ:=Fin.cases 2 (fun _ : Fin n=>1)
  let Q:=weightedParameterQuotient w p 2
  have hpFloor : HasCoefficientWeightFloor w p 2 :=
    normalizedRemainderWeightFloor p hZero hLinear
  have h : weightedParameterScale w p=MvPolynomial.C (Polynomial.X^2)*Q :=
    weightedParameterScale_factor w p 2 hpFloor
  have hC : weightedDropFirst (R:=R) n (MvPolynomial.C (Polynomial.X^2))=
      MvPolynomial.C (Polynomial.X^2) := by
    simp [weightedDropFirst]
  refine ⟨weightedDropFirst n Q,?_⟩
  calc
    weightedAffineScale n p=weightedDropFirst n (weightedParameterScale w p):=rfl
    _ = weightedDropFirst n (MvPolynomial.C (Polynomial.X^2)*Q):=
      congrArg (weightedDropFirst n) h
    _ = weightedDropFirst n (MvPolynomial.C (Polynomial.X^2))*weightedDropFirst n Q:=
      map_mul (weightedDropFirst n) _ _
    _ = MvPolynomial.C (Polynomial.X^2)*weightedDropFirst n Q:=
      congrArg (fun c=>c*weightedDropFirst n Q) hC
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
lemma weightedAffineScale_eval {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (z : Fin n → PowerSeries R) :
    MvPolynomial.aeval z (weightedAffineScale n p)=
      MvPolynomial.aeval
        (Fin.cases (PowerSeries.X^2) (fun j=>PowerSeries.X*z j)) p := by
  have hX : ∀ j : Fin (n+1),
      MvPolynomial.aeval z (weightedAffineScale n (MvPolynomial.X j : MvPolynomial (Fin (n+1)) R))=
      Fin.cases (PowerSeries.X^2) (fun j=>PowerSeries.X*z j) j := by
    refine Fin.cases ?_ (fun j=>?_)
    · rw [weightedAffineScale_parameter]
      simp [PowerSeries.algebraMap_apply']
    · rw [weightedAffineScale_coordinate]
      simp [PowerSeries.algebraMap_apply']
  induction p using MvPolynomial.induction_on with
  | C a=>simp [weightedAffineScale_C,PowerSeries.algebraMap_apply']
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p j hp=>simp only [map_mul,hp,hX,MvPolynomial.aeval_X]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def weightedRootSeries {R : Type} [CommRing R] (rho : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun k=>PowerSeries.coeff (k+1) (PowerSeries.expand 2 (by decide) rho))
lemma weightedRootSeries_mul_X {R : Type} [CommRing R] (rho : PowerSeries R)
    (hZero : PowerSeries.constantCoeff rho=0) :
    weightedRootSeries rho*PowerSeries.X=PowerSeries.expand 2 (by decide) rho := by
  have h:=PowerSeries.eq_shift_mul_X_add_const (PowerSeries.expand 2 (by decide) rho)
  simpa [weightedRootSeries,PowerSeries.constantCoeff_expand,hZero] using h.symm
lemma weightedRootSeries_coeff {R : Type} [CommRing R] (rho : PowerSeries R)
    (N : ℕ) (hN : 0 < N) :
    PowerSeries.coeff (2*N-1) (weightedRootSeries rho)=PowerSeries.coeff N rho := by
  rw [weightedRootSeries,PowerSeries.coeff_mk]
  have hIndex : 2*N-1+1=2*N:=by omega
  rw [hIndex,PowerSeries.coeff_expand_mul]
lemma weightedRootSeries_constant {R : Type} [CommRing R] (rho : PowerSeries R) :
    PowerSeries.constantCoeff (weightedRootSeries rho)=0 := by
  change PowerSeries.coeff 1 (PowerSeries.expand 2 (by decide) rho)=0
  exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) rho (by decide)
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
lemma weightedRootSeries_evaluation {R : Type} [CommRing R] {n : ℕ}
    (rho : Fin n → PowerSeries R) (hZero : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (p : MvPolynomial (Fin (n+1)) R) :
    PowerSeries.expand 2 (by decide)
      (MvPolynomial.aeval (Fin.cases PowerSeries.X rho) p)=
    MvPolynomial.aeval (Fin.cases (PowerSeries.X^2)
      (fun j=>PowerSeries.X*weightedRootSeries (rho j))) p := by
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin (n+1) → PowerSeries R=>MvPolynomial.aeval f p)
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · exact PowerSeries.expand_X 2 (by decide)
  · change PowerSeries.expand 2 (by decide) (rho i)=PowerSeries.X*weightedRootSeries (rho i)
    rw [mul_comm,weightedRootSeries_mul_X _ (hZero i)]
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma weighted_normalized_implicit_system {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (hZero : ∀ i,(H i).coeff 0=0)
    (hJac : ∀ i j : Fin n,(H i).coeff (Finsupp.single j.succ 1)=if i=j then 1 else 0)
    (rho : Fin n → PowerSeries R)
    (hConst : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (hRoot : ∀ i,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H i)=0) :
    ∃ P : Fin n → MvPolynomial (Fin n) (Polynomial R),
      (∀ i,weightedAffineScale n (H i)=MvPolynomial.C Polynomial.X*
        (MvPolynomial.X i+MvPolynomial.C Polynomial.X*P i)) ∧
      (∀ i,MvPolynomial.aeval (fun j=>weightedRootSeries (rho j))
        (MvPolynomial.X i+MvPolynomial.C Polynomial.X*P i)=0) := by
  classical
  let G : Fin n → MvPolynomial (Fin (n+1)) R:=fun i=>H i-MvPolynomial.X i.succ
  have hGZero : ∀ i,(G i).coeff 0=0:=by
    intro i
    simp [G,MvPolynomial.coeff_sub,hZero]
  have hGLinear : ∀ i j : Fin n,(G i).coeff (Finsupp.single j.succ 1)=0 := by
    intro i j
    simp only [G,MvPolynomial.coeff_sub,hJac,MvPolynomial.coeff_X]
    have hEq : (Finsupp.single i.succ 1 : Fin (n+1) →₀ ℕ)=Finsupp.single j.succ 1 ↔ i=j := by
      constructor
      · intro h
        exact (Fin.succ_injective n) ((Finsupp.single_left_injective (by decide : (1 : ℕ)≠0)) h)
      · rintro rfl
        rfl
    simp [hEq]
  have hP : ∀ i,∃ p : MvPolynomial (Fin n) (Polynomial R),
      weightedAffineScale n (G i)=MvPolynomial.C (Polynomial.X^2)*p :=
    fun i=>weightedAffineScale_normalized_remainder (G i) (hGZero i) (hGLinear i)
  choose P hP using hP
  have hScale : ∀ i,weightedAffineScale n (H i)=MvPolynomial.C Polynomial.X*
      (MvPolynomial.X i+MvPolynomial.C Polynomial.X*P i) := by
    intro i
    have hDecomp : H i=MvPolynomial.X i.succ+G i:=by dsimp [G];ring
    rw [hDecomp,map_add,weightedAffineScale_coordinate,hP]
    rw [MvPolynomial.C_pow]
    ring
  refine ⟨P,hScale,?_⟩
  intro i
  have hEval : MvPolynomial.aeval (fun j=>weightedRootSeries (rho j))
      (weightedAffineScale n (H i))=0 := by
    rw [weightedAffineScale_eval,←weightedRootSeries_evaluation rho hConst,hRoot i,map_zero]
  rw [hScale i,map_mul,MvPolynomial.aeval_C] at hEval
  have hX : algebraMap (Polynomial R) (PowerSeries R) Polynomial.X=PowerSeries.X:=by
    simp [PowerSeries.algebraMap_apply']
  rw [hX] at hEval
  apply PowerSeries.X_mul_injective
  simpa only [mul_zero] using hEval
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
lemma weightedAffineScale_pderiv {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (j : Fin n) :
    MvPolynomial.pderiv j (weightedAffineScale n p)=
      MvPolynomial.C (Polynomial.X : Polynomial R)*
        weightedAffineScale n (MvPolynomial.pderiv j.succ p) := by
  classical
  have hX : ∀ k : Fin (n+1),
      MvPolynomial.pderiv j (weightedAffineScale n (MvPolynomial.X k : MvPolynomial (Fin (n+1)) R))=
      MvPolynomial.C (Polynomial.X : Polynomial R)*
        weightedAffineScale n (MvPolynomial.pderiv j.succ (MvPolynomial.X k : MvPolynomial (Fin (n+1)) R)) := by
    refine Fin.cases ?_ (fun i=>?_)
    · simp [weightedAffineScale_parameter,MvPolynomial.pderiv_X,Pi.single_apply,Fin.succ_ne_zero]
    · rw [weightedAffineScale_coordinate]
      by_cases hij : i=j
      · subst i
        simp [MvPolynomial.pderiv_X,Pi.single_apply]
      · simp [MvPolynomial.pderiv_X,Pi.single_apply,hij,Fin.succ_inj]
  induction p using MvPolynomial.induction_on with
  | C a=>simp [weightedAffineScale_C]
  | add p q hp hq=>simp only [map_add,hp,hq,mul_add]
  | mul_X p k hp=>
    simp only [map_mul,MvPolynomial.pderiv_mul,map_add,hp,hX]
    ring
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma mvPolynomial_parameter_mul_injective {R σ : Type} [CommRing R]
    {p q : MvPolynomial σ (Polynomial R)}
    (h : MvPolynomial.C Polynomial.X*p=MvPolynomial.C Polynomial.X*q) : p=q := by
  apply MvPolynomial.ext
  intro e
  have hCoeff:=congrArg (MvPolynomial.coeff e) h
  simp only [MvPolynomial.coeff_C_mul] at hCoeff
  apply Polynomial.ext
  intro k
  have hNext:=congrArg (fun z : Polynomial R=>z.coeff (k+1)) hCoeff
  simpa only [Polynomial.coeff_X_mul] using hNext
lemma weightedAffineScale_normalized_partial {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (q : MvPolynomial (Fin n) (Polynomial R))
    (h : weightedAffineScale n p=MvPolynomial.C Polynomial.X*q) (j : Fin n) :
    weightedAffineScale n (MvPolynomial.pderiv j.succ p)=MvPolynomial.pderiv j q := by
  have hDer:=congrArg (MvPolynomial.pderiv j) h
  rw [weightedAffineScale_pderiv,MvPolynomial.pderiv_C_mul] at hDer
  exact mvPolynomial_parameter_mul_injective hDer
lemma weightedAffineScale_normalized_jacobian {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (Q : Fin n → MvPolynomial (Fin n) (Polynomial R))
    (h : ∀ i,weightedAffineScale n (H i)=MvPolynomial.C Polynomial.X*Q i) :
    weightedAffineScale n (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j.succ (H i))).det=
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (Q i))).det := by
  classical
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact weightedAffineScale_normalized_partial (H i) (Q i) (h i) j
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def affineTailExponent {n : ℕ} (e : Fin (n+1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun j=>e j.succ) (by intro j hj;exact Finset.mem_univ j)
lemma affineTailExponent_apply {n : ℕ} (e : Fin (n+1) →₀ ℕ) (j : Fin n) :
    affineTailExponent e j=e j.succ := rfl
lemma weightedDropFirst_monomial {R : Type} [CommRing R] {n : ℕ}
    (e : Fin (n+1) →₀ ℕ) (a : Polynomial R) :
    weightedDropFirst n (MvPolynomial.monomial e a)=MvPolynomial.monomial (affineTailExponent e) a := by
  classical
  rw [weightedDropFirst,MvPolynomial.eval₂Hom_monomial,MvPolynomial.monomial_eq]
  rw [e.prod_fintype (fun j k=>(Fin.cases 1 MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R))^k) (by simp)]
  rw [(affineTailExponent e).prod_fintype (fun j k=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R))^k) (by simp)]
  simp only [Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,one_pow,one_mul,affineTailExponent_apply]
lemma weightedAffineScale_monomial {R : Type} [CommRing R] {n : ℕ}
    (e : Fin (n+1) →₀ ℕ) (a : R) :
    weightedAffineScale n (MvPolynomial.monomial e a)=
      MvPolynomial.monomial (affineTailExponent e)
        (Polynomial.C a*Polynomial.X^(Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e)) := by
  rw [weightedAffineScale,RingHom.comp_apply,weightedParameterScale_monomial,weightedDropFirst_monomial]
lemma affine_weight_decomposition {n : ℕ} (e : Fin (n+1) →₀ ℕ) :
    Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e=
      2*e 0+(affineTailExponent e).sum (fun _ k=>k) := by
  classical
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_succ,
    (affineTailExponent e).sum_fintype (fun _ k=>k) (by simp)]
  simp only [Fin.cases_zero,Fin.cases_succ,smul_eq_mul,mul_one,affineTailExponent_apply]
  rw [mul_comm]
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma affineTailExponent_single_plus {n : ℕ} (N : ℕ) (b : Fin n →₀ ℕ) :
    affineTailExponent (Finsupp.single 0 N+b.mapDomain Fin.succ)=b := by
  classical
  ext i
  simp [affineTailExponent_apply,Finsupp.mapDomain_apply (Fin.succ_injective n)]
lemma affineExponent_zero_single_plus {n : ℕ} (N : ℕ) (b : Fin n →₀ ℕ) :
    ((Finsupp.single 0 N+b.mapDomain Fin.succ) : Fin (n+1) →₀ ℕ) 0=N := by
  classical
  simp only [Finsupp.add_apply,Finsupp.single_eq_same]
  have hZero : b.mapDomain Fin.succ 0=0:=by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i,hi⟩
    exact Fin.succ_ne_zero i hi
  rw [hZero,add_zero]
lemma affineExponent_eq_iff {n : ℕ} (e : Fin (n+1) →₀ ℕ) (N : ℕ) (b : Fin n →₀ ℕ) :
    affineTailExponent e=b ∧
      Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e=2*N+b.sum (fun _ k=>k) ↔
      e=Finsupp.single 0 N+b.mapDomain Fin.succ := by
  classical
  constructor
  · rintro ⟨ht,hw⟩
    have hZero : e 0=N := by
      rw [affine_weight_decomposition,ht] at hw
      omega
    ext j
    refine Fin.cases ?_ (fun i=>?_) j
    · rw [hZero,affineExponent_zero_single_plus]
    · have h:=congrArg (fun v : Fin n →₀ ℕ=>v i) ht
      simpa [affineTailExponent_apply,Finsupp.mapDomain_apply (Fin.succ_injective n)] using h
  · rintro rfl
    rw [affineTailExponent_single_plus,affine_weight_decomposition,
      affineExponent_zero_single_plus,affineTailExponent_single_plus]
    exact ⟨rfl,rfl⟩
lemma weightedAffineScale_coefficient {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (N : ℕ) (b : Fin n →₀ ℕ) :
    ((weightedAffineScale n p).coeff b).coeff (2*N+b.sum (fun _ k=>k))=
      p.coeff (Finsupp.single 0 N+b.mapDomain Fin.succ) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a=>
    rw [weightedAffineScale_monomial,MvPolynomial.coeff_monomial]
    by_cases hTail : affineTailExponent e=b
    · rw [if_pos hTail,Polynomial.coeff_C_mul_X_pow]
      have hEq : 2*N+b.sum (fun _ k=>k)=
          Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e ↔
          e=Finsupp.single 0 N+b.mapDomain Fin.succ := by
        simpa only [hTail,true_and,eq_comm] using (affineExponent_eq_iff e N b)
      simp only [hEq,MvPolynomial.coeff_monomial]
    · rw [if_neg hTail,Polynomial.coeff_zero,MvPolynomial.coeff_monomial]
      apply (if_neg ?_).symm
      intro he
      subst e
      exact hTail (affineTailExponent_single_plus N b)
  | add p q hp hq=>simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hp,hq]
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma weighted_implicit_numerator {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (P : Fin n → MvPolynomial (Fin n) (Polynomial R))
    (hScale : ∀ i,weightedAffineScale n (H i)=MvPolynomial.C Polynomial.X*
      (MvPolynomial.X i+MvPolynomial.C Polynomial.X*P i))
    (i : Fin n) (b : Fin n →₀ ℕ) :
    weightedAffineScale n (MvPolynomial.X i.succ*
      (∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*
      (Matrix.of (fun k j : Fin n=>MvPolynomial.pderiv j.succ (H k))).det)=
      MvPolynomial.C (Polynomial.X^(1+2*b.sum (fun _ k=>k)))*
        (MvPolynomial.X i*(∏ j : Fin n,P j^(b j))*
          (Matrix.of (fun k j : Fin n=>MvPolynomial.pderiv j
            (MvPolynomial.X k+MvPolynomial.C Polynomial.X*P k))).det) := by
  classical
  have hG : ∀ j,weightedAffineScale n (H j-MvPolynomial.X j.succ)=
      MvPolynomial.C (Polynomial.X^2)*P j := by
    intro j
    rw [map_sub,hScale j,weightedAffineScale_coordinate]
    rw [MvPolynomial.C_pow]
    ring
  have hProd : (∏ j : Fin n,(MvPolynomial.C (Polynomial.X^2)*P j)^(b j))=
      MvPolynomial.C (Polynomial.X^(2*b.sum (fun _ k=>k)))*
        ∏ j : Fin n,P j^(b j) := by
    simp only [mul_pow,Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum,←MvPolynomial.C_pow,←pow_mul,
      b.sum_fintype (fun _ k=>k) (by simp)]
  simp only [MvPolynomial.C_pow] at hProd
  simp only [map_mul,map_prod,map_pow,weightedAffineScale_coordinate,hG]
  rw [weightedAffineScale_normalized_jacobian H _ hScale,hProd]
  rw [pow_add,pow_one]
  ring
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_weighted_shift_coefficient {R : Type} [CommRing R]
    (f : Polynomial R) (N B : ℕ) (hN : 0 < N) :
    ((-Polynomial.X)^B*f).coeff (2*N-1)=
      (-1 : R)^B*(Polynomial.X^(1+2*B)*f).coeff (2*N+B) := by
  have hSign : (-Polynomial.X : Polynomial R)^B=
      Polynomial.C ((-1 : R)^B)*Polynomial.X^B := by
    rw [neg_pow,map_pow,map_neg,map_one]
  rw [hSign,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_pow_mul']
  by_cases hB : B ≤ 2*N-1
  · have hB' : 1+2*B ≤ 2*N+B:=by omega
    have hIndex : 2*N-1-B=2*N+B-(1+2*B):=by omega
    simp only [if_pos hB,if_pos hB',hIndex]
  · have hB' : ¬1+2*B ≤ 2*N+B:=by omega
    simp only [if_neg hB,if_neg hB']
lemma weighted_implicit_term_coefficient {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (P : Fin n → MvPolynomial (Fin n) (Polynomial R))
    (hScale : ∀ a,weightedAffineScale n (H a)=MvPolynomial.C Polynomial.X*
      (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a))
    (i : Fin n) (N : ℕ) (hN : 0 < N) (b : Fin n →₀ ℕ) :
    ((-Polynomial.X)^(b.sum (fun _ k=>k))*
      (MvPolynomial.X i*(∏ j : Fin n,P j^(b j))*
        (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
          (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a))).det).coeff b).coeff (2*N-1)=
      (-1 : R)^(b.sum (fun _ k=>k))*
        (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*
          (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
            (Finsupp.single 0 N+b.mapDomain Fin.succ) := by
  have h:=weightedAffineScale_coefficient
    (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*
      (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det) N b
  rw [weighted_implicit_numerator H P hScale i b,MvPolynomial.coeff_C_mul] at h
  rw [polynomial_weighted_shift_coefficient _ N _ hN,h]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_jacobian_base_change {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (H : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial.map f (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det=
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (MvPolynomial.map f (H i)))).det := by
  classical
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact MvPolynomial.pderiv_map.symm
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentEulerLinear_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=AddMonoidAlgebra.single e ((e i : R)*a) := by
  change (Finsupp.lsum R (fun e : Fin n →₀ ℤ=>(e i : R) •
    (AddMonoidAlgebra.lsingle e : R →ₗ[R] MultivariateLaurent n R))) (Finsupp.single e a)=_
  rw [Finsupp.lsum_single]
  simp only [LinearMap.smul_apply,AddMonoidAlgebra.lsingle_apply,AddMonoidAlgebra.smul_single,smul_eq_mul]
lemma laurentEulerLinear_leibniz {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentEulerLinear i (p*q)=p*laurentEulerLinear i q+q*laurentEulerLinear i p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [add_mul,map_add,hp,hq,mul_add];ring
  | single e a=>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add p q hp hq=>simp only [mul_add,map_add,hp,hq,add_mul];ring
    | single f b=>
      simp only [AddMonoidAlgebra.single_mul_single,laurentEulerLinear_single,Finsupp.add_apply,
        Int.cast_add]
      rw [add_comm f e,←AddMonoidAlgebra.single_add]
      congr 1
      ring
noncomputable def laurentEuler {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R) where
  toLinearMap:=laurentEulerLinear i
  map_one_eq_zero':=by
    change laurentEulerLinear i (AddMonoidAlgebra.single 0 1)=0
    simp [laurentEulerLinear_single]
  leibniz':=by
    intro p q
    simpa only [smul_eq_mul] using laurentEulerLinear_leibniz i p q
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentPartial {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R):=
  AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R) • laurentEuler i
lemma laurentPartial_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentPartial i (AddMonoidAlgebra.single e a)=
      AddMonoidAlgebra.single (e-Finsupp.single i (1 : ℤ)) ((e i : R)*a) := by
  rw [laurentPartial,Derivation.smul_apply]
  change AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R)*
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=_
  rw [laurentEulerLinear_single,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  abel
lemma laurentResidueExponent_apply {n : ℕ} (i : Fin n) : laurentResidueExponent n i=-1:=rfl
lemma laurentResidue_single {R : Type} [CommRing R] {n : ℕ} (e : Fin n →₀ ℤ) (a : R) :
    laurentResidue (AddMonoidAlgebra.single e a)=if e=laurentResidueExponent n then a else 0 := by
  classical
  change Finsupp.single e a (laurentResidueExponent n)=_
  simp only [Finsupp.single_apply]
lemma laurentResidue_partial_eq_zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (p : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p)=0 := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [map_add,hp,hq,zero_add]
  | single e a=>
    rw [laurentPartial_single,laurentResidue_single]
    by_cases h : e-Finsupp.single i (1 : ℤ)=laurentResidueExponent n
    · have hi:=congrArg (fun b : Fin n →₀ ℤ=>b i) h
      simp only [Finsupp.sub_apply,Finsupp.single_eq_same,laurentResidueExponent_apply] at hi
      have he : e i=0:=by omega
      simp [h,he]
    · simp [h]
lemma laurentResidue_integration_by_parts {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p*q)=-laurentResidue (p*laurentPartial i q) := by
  have hh:=laurentResidue_partial_eq_zero i (p*q)
  rw [Derivation.leibniz,map_add] at hh
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [smul_eq_mul,mul_comm,add_comm] using hh
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
def LaurentNonnegativeAt {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p : MultivariateLaurent n R) : Prop:=∀ e : Fin n →₀ ℤ,e i < 0 → p.coeff e=0
lemma LaurentNonnegativeAt.zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    LaurentNonnegativeAt i (0 : MultivariateLaurent n R) := by intro e he;simp
lemma LaurentNonnegativeAt.single {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (e : Fin n →₀ ℤ) (a : R) (he : 0 ≤ e i) :
    LaurentNonnegativeAt i (AddMonoidAlgebra.single e a) := by
  classical
  intro f hf
  have hn : e≠f:=by intro h;subst f;omega
  simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,hn]
lemma LaurentNonnegativeAt.one {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    LaurentNonnegativeAt i (1 : MultivariateLaurent n R) := by
  change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 1)
  exact LaurentNonnegativeAt.single i 0 1 (by simp)
lemma LaurentNonnegativeAt.add {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p q : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (hq : LaurentNonnegativeAt i q) :
    LaurentNonnegativeAt i (p+q) := by
  intro e he
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp e he,hq e he,add_zero]
lemma LaurentNonnegativeAt.mul {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p q : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (hq : LaurentNonnegativeAt i q) :
    LaurentNonnegativeAt i (p*q) := by
  classical
  intro t ht
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases h : e+f=t
  · have hc:=congrArg (fun d : Fin n →₀ ℤ=>d i) h
    simp only [Finsupp.add_apply] at hc
    by_cases heNeg : e i < 0
    · simp only [if_pos h,hp e heNeg,zero_mul]
    · have hfNeg : f i < 0:=by omega
      simp only [if_pos h,hq f hfNeg,mul_zero]
  · simp only [if_neg h]
lemma LaurentNonnegativeAt.pow {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (k : ℕ) :
    LaurentNonnegativeAt i (p^k) := by
  induction k with
  | zero=>simpa using LaurentNonnegativeAt.one (R:=R) i
  | succ k ih=>simpa only [pow_succ] using ih.mul hp
lemma LaurentNonnegativeAt.residue_eq_zero {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) : laurentResidue p=0 := by
  change p.coeff (laurentResidueExponent n)=0
  exact hp _ (by rw [laurentResidueExponent_apply];decide)
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentCoordinateUnit {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    (MultivariateLaurent n R)ˣ where
  val:=AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) 1
  inv:=AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1
  val_inv:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
  inv_val:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
lemma laurentPartial_coordinate {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)=if i=j then 1 else 0 := by
  classical
  change laurentPartial j (AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [laurentPartial_single]
  by_cases hij : i=j
  · subst j
    simp [AddMonoidAlgebra.one_def]
  · simp [Finsupp.single_apply,hij]
lemma laurentCoordinate_jacobian {R : Type} [CommRing R] (n : ℕ) :
    laurentJacobian (fun i : Fin n=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
  classical
  change (Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))).det=1
  have hM : Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,laurentPartial_coordinate,Matrix.one_apply]
  rw [hM,Matrix.det_one]
lemma laurentCoordinate_inverse_product {R : Type} [CommRing R] (n : ℕ) :
    (∏ i : Fin n,(↑(laurentCoordinateUnit (R:=R) i)⁻¹ : MultivariateLaurent n R))=
      AddMonoidAlgebra.single (laurentResidueExponent n) 1 := by
  classical
  change (∏ i : Fin n,AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  · ext j
    simp [laurentResidueExponent_apply,Finsupp.single_apply]
  · simp
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialToLaurent {R : Type} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n) R →ₐ[R] MultivariateLaurent n R :=
  MvPolynomial.aeval (fun i=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))
lemma polynomialToLaurent_nonnegative {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (i : Fin n) :
    LaurentNonnegativeAt i (polynomialToLaurent p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [polynomialToLaurent,MvPolynomial.aeval_C]
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 a)
    exact LaurentNonnegativeAt.single i 0 a (by simp)
  | add p q hp hq=>simpa only [map_add] using hp.add hq
  | mul_X p j hp=>
    rw [map_mul]
    apply hp.mul
    simp only [polynomialToLaurent,MvPolynomial.aeval_X]
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R))
    exact LaurentNonnegativeAt.single i _ _ (by simp [Finsupp.single_apply];split_ifs <;> omega)
lemma polynomialToLaurent_partial {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (j : Fin n) :
    laurentPartial j (polynomialToLaurent p)=polynomialToLaurent (MvPolynomial.pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [polynomialToLaurent,MvPolynomial.aeval_C,MvPolynomial.pderiv_C,map_zero]
    exact (laurentPartial j).map_algebraMap a
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>
    have hX : laurentPartial j (polynomialToLaurent (MvPolynomial.X i : MvPolynomial (Fin n) R))=
        polynomialToLaurent (MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial (Fin n) R)) := by
      simp only [polynomialToLaurent,MvPolynomial.aeval_X,laurentPartial_coordinate,MvPolynomial.pderiv_X]
      by_cases h : i=j <;> simp [Pi.single_apply,h,eq_comm]
    rw [map_mul,Derivation.leibniz,hp,hX,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    simp only [smul_eq_mul]
    ring
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def naturalLaurentExponent {n : ℕ} : (Fin n →₀ ℕ) →+ (Fin n →₀ ℤ):=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
lemma naturalLaurentExponent_apply {n : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) :
    naturalLaurentExponent e i=(e i : ℤ) := rfl
lemma polynomialToLaurent_eq_mapDomain {R : Type} [CommRing R] {n : ℕ} :
    (polynomialToLaurent : MvPolynomial (Fin n) R →ₐ[R] MultivariateLaurent n R)=
      AddMonoidAlgebra.mapDomainAlgHom R R naturalLaurentExponent := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polynomialToLaurent,MvPolynomial.aeval_X,AddMonoidAlgebra.mapDomainAlgHom_apply]
  change (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)=
    AddMonoidAlgebra.mapDomain naturalLaurentExponent (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R)=_
  apply congrArg (fun e=>AddMonoidAlgebra.single e (1 : R))
  ext j
  simp [naturalLaurentExponent_apply,Finsupp.single_apply]
lemma polynomialToLaurent_monomial {R : Type} [CommRing R] {n : ℕ}
    (e : Fin n →₀ ℕ) (a : R) :
    polynomialToLaurent (MvPolynomial.monomial e a)=AddMonoidAlgebra.single (naturalLaurentExponent e) a := by
  rw [polynomialToLaurent_eq_mapDomain]
  exact AddMonoidAlgebra.mapDomain_single
lemma polynomialToLaurent_residue_shift {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (b : Fin n →₀ ℕ) :
    laurentResidue (polynomialToLaurent p*
      AddMonoidAlgebra.single (laurentResidueExponent n-naturalLaurentExponent b) 1)=p.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a=>
    rw [polynomialToLaurent_monomial,AddMonoidAlgebra.single_mul_single,laurentResidue_single]
    have hEq : naturalLaurentExponent e+(laurentResidueExponent n-naturalLaurentExponent b)=laurentResidueExponent n ↔ e=b := by
      constructor
      · intro h
        have he : naturalLaurentExponent e=naturalLaurentExponent b:=by
          apply add_right_cancel (b:=laurentResidueExponent n-naturalLaurentExponent b)
          calc
            _ = laurentResidueExponent n:=h
            _ = _:=by abel
        ext i
        have hi:=congrArg (fun f : Fin n →₀ ℤ=>f i) he
        simpa only [naturalLaurentExponent_apply,Int.natCast_inj] using hi
      · rintro rfl
        abel
    simp only [hEq,mul_one,MvPolynomial.coeff_monomial]
  | add p q hp hq=>simp only [map_add,add_mul,MvPolynomial.coeff_add,hp,hq]
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def finiteNaturalExponent {n : ℕ} (b : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ b (by intro i hi;exact Finset.mem_univ i)
lemma finiteNaturalExponent_apply {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    finiteNaturalExponent b i=b i := rfl
lemma laurent_coordinate_inverse_powers {R : Type} [CommRing R] {n : ℕ}
    (b : Fin n → ℕ) :
    (∏ j : Fin n,(↑(laurentCoordinateUnit (R:=R) j)⁻¹ : MultivariateLaurent n R)^(b j+1))=
      AddMonoidAlgebra.single (laurentResidueExponent n-naturalLaurentExponent (finiteNaturalExponent b)) 1 := by
  classical
  change (∏ j : Fin n,(AddMonoidAlgebra.single (-Finsupp.single j (1 : ℤ)) (1 : R))^(b j+1))=_
  simp only [AddMonoidAlgebra.single_pow,one_pow]
  rw [AddMonoidAlgebra.prod_single]
  simp only [Finset.prod_const_one]
  apply congrArg (fun e=>AddMonoidAlgebra.single e (1 : R))
  ext i
  simp [Finsupp.single_apply,laurentResidueExponent_apply,naturalLaurentExponent_apply,
    finiteNaturalExponent_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  ring
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma aeval_map_coefficient_algebra {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (g : Fin n → S) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval g (MvPolynomial.map (algebraMap R S) p)=MvPolynomial.aeval g p := by
  change MvPolynomial.eval₂ (RingHom.id S) g (MvPolynomial.map (algebraMap R S) p)=
    MvPolynomial.eval₂ (algebraMap R S) g p
  rw [MvPolynomial.eval₂_map,RingHom.id_comp]
lemma polynomial_implicit_root_coefficient {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) (Polynomial R)) (rho : Fin n → PowerSeries R)
    (hRoot : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C Polynomial.X*P i)=0)
    (i : Fin n) (k : ℕ) :
    PowerSeries.coeff k (rho i)=
      ∑ b : Fin n → Fin (k+1),
        ((-Polynomial.X)^(∑ j : Fin n,(b j).val)*
          (MvPolynomial.X i*
            (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
              (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a))).det*
            ∏ j : Fin n,P j^(b j).val).coeff
              (finiteNaturalExponent (fun j=>(b j).val))).coeff k := by
  classical
  let f : Polynomial R →+* PowerSeries R:=algebraMap (Polynomial R) (PowerSeries R)
  let Ps : Fin n → MvPolynomial (Fin n) (PowerSeries R):=fun j=>MvPolynomial.map f (P j)
  have hX : f Polynomial.X=PowerSeries.X:=by simp [f,PowerSeries.algebraMap_apply']
  have hMapH : ∀ a : Fin n,MvPolynomial.map f (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a)=
      MvPolynomial.X a+MvPolynomial.C PowerSeries.X*Ps a:=by intro a;simp [Ps,hX]
  have hRootS : ∀ a : Fin n,MvPolynomial.aeval rho (MvPolynomial.X a+MvPolynomial.C PowerSeries.X*Ps a)=0 := by
    intro a
    rw [←hMapH a]
    exact (aeval_map_coefficient_algebra rho _).trans (hRoot a)
  have h:=formal_implicit_finite_coefficient_formula Ps rho hRootS (MvPolynomial.X i) k
  simp only [MvPolynomial.aeval_X,map_sum] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro b hb
  have hTerm : (-PowerSeries.X)^(∑ j : Fin n,(b j).val)*
      (MvPolynomial.X i*
        (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
          (MvPolynomial.X a+MvPolynomial.C PowerSeries.X*Ps a))).det*
        ∏ j : Fin n,Ps j^(b j).val).coeff
          (finiteNaturalExponent (fun j=>(b j).val))=
      f ((-Polynomial.X)^(∑ j : Fin n,(b j).val)*
        (MvPolynomial.X i*
          (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
            (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a))).det*
          ∏ j : Fin n,P j^(b j).val).coeff
            (finiteNaturalExponent (fun j=>(b j).val))) := by
    rw [map_mul,map_pow,map_neg,hX]
    congr 1
    rw [←MvPolynomial.coeff_map]
    congr 1
    simp only [map_mul,map_prod,map_pow,MvPolynomial.map_X,
      polynomial_jacobian_base_change,hMapH,Ps]
  change PowerSeries.coeff k
    ((-PowerSeries.X)^(∑ j : Fin n,(b j).val)*
      (MvPolynomial.X i*
        (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
          (MvPolynomial.X a+MvPolynomial.C PowerSeries.X*Ps a))).det*
        ∏ j : Fin n,Ps j^(b j).val).coeff
          (finiteNaturalExponent (fun j=>(b j).val)))=_
  rw [hTerm]
  simp only [f,PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq,Polynomial.coeff_coe]
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_root_coefficient {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (hZero : ∀ i,(H i).coeff 0=0)
    (hJac : ∀ i j : Fin n,(H i).coeff (Finsupp.single j.succ 1)=if i=j then 1 else 0)
    (rho : Fin n → PowerSeries R)
    (hConst : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (hRoot : ∀ i,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H i)=0)
    (i : Fin n) (N : ℕ) (hN : 0 < N) :
    PowerSeries.coeff N (rho i)=
      ∑ b : Fin n → Fin (2*N),(-1 : R)^(∑ j : Fin n,(b j).val)*
        (MvPolynomial.X i.succ*
          (∏ j : Fin n,(H j-MvPolynomial.X j.succ)^((b j).val))*
          (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
          (Finsupp.single 0 N+(finiteNaturalExponent (fun j=>(b j).val)).mapDomain Fin.succ) := by
  classical
  obtain ⟨P,hScale,hP⟩:=weighted_normalized_implicit_system H hZero hJac rho hConst hRoot
  have h:=polynomial_implicit_root_coefficient P (fun j=>weightedRootSeries (rho j)) hP i (2*N-1)
  rw [weightedRootSeries_coeff _ N hN] at h
  have hIndex : 2*N-1+1=2*N:=by omega
  try rw [hIndex] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro b hb
  let bb : Fin n →₀ ℕ:=finiteNaturalExponent (fun j=>(b j).val)
  have hSum : bb.sum (fun _ k=>k)=∑ j : Fin n,(b j).val := by
    rw [Finsupp.sum_fintype bb (fun _ k=>k) (by simp)]
    rfl
  have hTerm:=weighted_implicit_term_coefficient H P hScale i N hN bb
  have hNumerator :
      MvPolynomial.X i*
        (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
          (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a))).det*
        ∏ j : Fin n,P j^(b j).val=
      MvPolynomial.X i*(∏ j : Fin n,P j^(b j).val)*
        (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j
          (MvPolynomial.X a+MvPolynomial.C Polynomial.X*P a))).det := by ring
  rw [hNumerator]
  simpa only [hSum,bb,finiteNaturalExponent_apply] using hTerm
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicit_coefficient_sharp_cutoff {K : Type} [CommSemiring K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hP : ∀ j e,e ∈ (P j).support →
      2 ≤ Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1)) e)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N ≤ b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  classical
  let w : Fin (n+1) → ℕ:=Fin.cases 2 (fun _=>1)
  have hProd : HasCoefficientWeightFloor w (∏ j : Fin n,(P j)^(b j))
      (2*b.sum (fun _ k=>k)) := by
    have hh:=HasCoefficientWeightFloor.prod Finset.univ (fun j=>(P j)^(b j))
      (fun j=>2*b j) (fun j _=>(show HasCoefficientWeightFloor w (P j) 2 from hP j).pow (b j))
    rw [b.sum_fintype (fun _ k=>k) (fun _=>rfl),Finset.mul_sum]
    exact hh
  have hX : HasCoefficientWeightFloor w (MvPolynomial.X i.succ : MvPolynomial (Fin (n+1)) K) 1 := by
    simpa only [w,Fin.cases_succ] using HasCoefficientWeightFloor.X (K:=K) w i.succ
  have hFull : HasCoefficientWeightFloor w
      (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta) (1+2*b.sum (fun _ k=>k)) := by
    simpa only [add_zero] using (hX.mul hProd).mul (HasCoefficientWeightFloor.zero_bound w Delta)
  apply hFull.coeff_eq_zero
  change Finsupp.weight (Fin.cases 2 (fun _ : Fin n=>1))
    (Finsupp.single 0 N+b.mapDomain Fin.succ) < 1+2*b.sum (fun _ k=>k)
  rw [implicitCoefficient_target_weight]
  omega
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_coefficient_sharp_cutoff {K : Type} [CommSemiring K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hZero : ∀ j,(P j).coeff 0=0)
    (hLinear : ∀ j i : Fin n,(P j).coeff (Finsupp.single i.succ 1)=0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N ≤ b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(P j)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  exact implicit_coefficient_sharp_cutoff P Delta
    (fun j=>implicitCoefficient_weight_floor_of_normalized (P j) (hZero j) (hLinear j)) i N b hLarge
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_sharp_cutoff {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) K) (Delta : MvPolynomial (Fin (n+1)) K)
    (hZero : ∀ j,(H j).coeff 0=0)
    (hJac : ∀ j k : Fin n,(H j).coeff (Finsupp.single k.succ 1)=if j=k then 1 else 0)
    (i : Fin n) (N : ℕ) (b : Fin n →₀ ℕ) (hLarge : 2*N ≤ b.sum (fun _ k=>k)) :
    (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*Delta).coeff
      (Finsupp.single 0 N+b.mapDomain Fin.succ)=0 := by
  classical
  apply normalized_implicit_coefficient_sharp_cutoff (fun j=>H j-MvPolynomial.X j.succ) Delta
    (fun j=>by simp [MvPolynomial.coeff_sub,hZero]) ?_ i N b hLarge
  intro j k
  simp only [MvPolynomial.coeff_sub,hJac,MvPolynomial.coeff_X]
  have he : (Finsupp.single j.succ 1 : Fin (n+1) →₀ ℕ)=Finsupp.single k.succ 1 ↔ j=k := by
    constructor
    · intro h
      exact (Fin.succ_injective n) ((Finsupp.single_left_injective (by decide : (1 : ℕ)≠0)) h)
    · intro h
      subst k
      rfl
  simp only [he,sub_self]
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_box_sum_extension {R : Type} [AddCommMonoid R] (n M : ℕ)
    (f : (Fin n → ℕ) → R)
    (hZero : ∀ b : Fin n → ℕ,M ≤ ∑ j : Fin n,b j → f b=0) :
    (∑ a : Fin n → Fin M,f (fun j=>(a j).val))=
      ∑ b : Fin n → Fin (M+1),f (fun j=>(b j).val) := by
  classical
  let E : (Fin n → Fin M) → (Fin n → Fin (M+1)):=fun a j=>(a j).castSucc
  have hE : Function.Injective E := by
    intro a b h
    funext j
    apply Fin.ext
    exact congrArg (fun t : Fin (M+1)=>t.val) (congrFun h j)
  apply Fintype.sum_of_injective E hE
    (fun a=>f (fun j=>(a j).val)) (fun b=>f (fun j=>(b j).val))
  · intro b hb
    apply hZero
    by_contra hNot
    have hSmall : ∀ j : Fin n,(b j).val < M := by
      intro j
      have hLe : (b j).val ≤ ∑ k : Fin n,(b k).val :=
        Finset.single_le_sum (f:=fun k : Fin n=>(b k).val) (fun k hk=>Nat.zero_le ((b k).val)) (Finset.mem_univ j)
      omega
    let a : Fin n → Fin M:=fun j=>⟨(b j).val,hSmall j⟩
    apply hb
    refine ⟨a,?_⟩
    funext j
    rfl
  · intro a
    rfl
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_root_finite_formula {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (hZero : ∀ i,(H i).coeff 0=0)
    (hJac : ∀ i j : Fin n,(H i).coeff (Finsupp.single j.succ 1)=if i=j then 1 else 0)
    (rho : Fin n → PowerSeries R)
    (hConst : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (hRoot : ∀ i,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H i)=0)
    (i : Fin n) (N : ℕ) :
    PowerSeries.coeff N (rho i)=
      ∑ b : Fin n → Fin (2*N+1),(-1 : R)^(∑ j : Fin n,(b j).val)*
        (MvPolynomial.X i.succ*
          (∏ j : Fin n,(H j-MvPolynomial.X j.succ)^((b j).val))*
          (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
          (Finsupp.single 0 N+(finiteNaturalExponent (fun j=>(b j).val)).mapDomain Fin.succ) := by
  classical
  let f : (Fin n → ℕ) → R:=fun b=>(-1 : R)^(∑ j : Fin n,b j)*
    (MvPolynomial.X i.succ*(∏ j : Fin n,(H j-MvPolynomial.X j.succ)^(b j))*
      (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
        (Finsupp.single 0 N+(finiteNaturalExponent b).mapDomain Fin.succ)
  have hZeroBig : ∀ b : Fin n → ℕ,2*N ≤ ∑ j : Fin n,b j → f b=0 := by
    intro b hb
    have hSum : (finiteNaturalExponent b).sum (fun _ k=>k)=∑ j : Fin n,b j := by
      rw [Finsupp.sum_fintype _ (fun _ k=>k) (by simp)]
      rfl
    have hLarge : 2*N ≤ (finiteNaturalExponent b).sum (fun _ k=>k):=by rwa [hSum]
    have hz:=normalized_implicit_sharp_cutoff H
      (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det
      hZero hJac i N (finiteNaturalExponent b) hLarge
    dsimp only [f]
    simp only [finiteNaturalExponent_apply] at hz
    rw [hz,mul_zero]
  change PowerSeries.coeff N (rho i)=∑ b : Fin n → Fin (2*N+1),f (fun j=>(b j).val)
  by_cases hN : 0 < N
  · have hRaw:=normalized_implicit_root_coefficient H hZero hJac rho hConst hRoot i N hN
    exact hRaw.trans (finite_box_sum_extension n (2*N) f hZeroBig)
  · have hN0 : N=0:=by omega
    subst N
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,hConst i]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    exact hZeroBig (fun j=>(b j).val) (Nat.zero_le _)
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
lemma normalized_implicit_root_coefficient_formula_proof {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (hZero : ∀ i,(H i).coeff 0=0)
    (hJac : ∀ i j : Fin n,(H i).coeff (Finsupp.single j.succ 1)=if i=j then 1 else 0)
    (rho : Fin n → PowerSeries R)
    (hConst : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (hRoot : ∀ i,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H i)=0)
    (i : Fin n) (N : ℕ) :
    PowerSeries.coeff N (rho i)=
      ∑ b : Fin n → Fin (2*N+1),
        if (∑ j : Fin n,(b j).val) ≤ 2*N then
          (-1 : R)^(∑ j : Fin n,(b j).val)*
            (MvPolynomial.X i.succ*
              (∏ j : Fin n,(H j-MvPolynomial.X j.succ)^((b j).val))*
              (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
              (Finsupp.single 0 N+
                (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                  (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
        else 0 := by
  classical
  rw [normalized_implicit_root_finite_formula H hZero hJac rho hConst hRoot i N]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hB : (∑ j : Fin n,(b j).val) ≤ 2*N
  · rw [if_pos hB]
    rfl
  · rw [if_neg hB]
    have hSum : (finiteNaturalExponent (fun j=>(b j).val)).sum (fun _ k=>k)=
        ∑ j : Fin n,(b j).val := by
      rw [Finsupp.sum_fintype _ (fun _ k=>k) (by simp)]
      rfl
    have hLarge : 2*N ≤ (finiteNaturalExponent (fun j=>(b j).val)).sum (fun _ k=>k):=by
      rw [hSum]
      omega
    have hz:=normalized_implicit_sharp_cutoff H
      (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det
      hZero hJac i N (finiteNaturalExponent (fun j=>(b j).val)) hLarge
    simp only [finiteNaturalExponent_apply] at hz
    rw [hz,mul_zero]
end APSCounting893.Main
end Component_34

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (hZero : ∀ i,(H i).coeff 0=0)
    (hJac : ∀ i j : Fin n,(H i).coeff (Finsupp.single j.succ 1)=if i=j then 1 else 0)
    (rho : Fin n → PowerSeries R)
    (hConst : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (hRoot : ∀ i,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H i)=0)
    (i : Fin n) (N : ℕ) :
    PowerSeries.coeff N (rho i)=
      ∑ b : Fin n → Fin (2*N+1),
        if (∑ j : Fin n,(b j).val) ≤ 2*N then
          (-1 : R)^(∑ j : Fin n,(b j).val)*
            (MvPolynomial.X i.succ*
              (∏ j : Fin n,(H j-MvPolynomial.X j.succ)^((b j).val))*
              (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
              (Finsupp.single 0 N+
                (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                  (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
        else 0 := by
  exact normalized_implicit_root_coefficient_formula_proof H hZero hJac rho hConst hRoot i N
