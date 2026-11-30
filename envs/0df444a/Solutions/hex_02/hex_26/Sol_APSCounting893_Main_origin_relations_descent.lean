-- Prove2me | solution 1 for APSCounting893.Main.origin_relations_descent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:56:22.775319+00:00
-- url     : https://prove2.me/submissions/34e79cb6-69a0-4c8e-93ca-8520bf206500

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coefficientFunctional {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) : MvPolynomial σ K :=
  AddMonoidAlgebra.map φ.toAddMonoidHom p

lemma coefficientFunctional_coeff {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (e : σ →₀ ℕ) :
    (coefficientFunctional φ p).coeff e = φ (p.coeff e) := rfl

lemma coefficientFunctional_degree_le {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    (coefficientFunctional φ p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  apply MvPolynomial.le_totalDegree
  apply MvPolynomial.mem_support_iff.mpr
  intro h
  have hq := MvPolynomial.mem_support_iff.mp he
  rw [coefficientFunctional_coeff,h,map_zero] at hq
  exact hq rfl

lemma coefficientFunctional_sum_monomials {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    coefficientFunctional φ p = ∑ e ∈ p.support, MvPolynomial.monomial e (φ (p.coeff e)) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coefficientFunctional_coeff,MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · simp [MvPolynomial.coeff_monomial,he]
  · have hzero := MvPolynomial.notMem_support_iff.mp he
    simp [MvPolynomial.coeff_monomial,he,hzero]

lemma coefficientFunctional_eval {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (x : σ → K) :
    MvPolynomial.eval x (coefficientFunctional φ p) =
      φ (MvPolynomial.eval (fun j => algebraMap K E (x j)) p) := by
  classical
  rw [coefficientFunctional_sum_monomials]
  conv_rhs => rw [MvPolynomial.eval_eq]
  simp only [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hmul : p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k) =
      (e.prod (fun j k => x j^k)) • p.coeff e := by
    rw [Algebra.smul_def,map_finsuppProd]
    simp only [map_pow]
    exact mul_comm _ _
  change φ (p.coeff e) * e.prod (fun j k => x j^k) =
    φ (p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k))
  rw [hmul,map_smul,smul_eq_mul,mul_comm]

lemma exists_base_coefficient_certificate {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ q : MvPolynomial σ K, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : σ → K, MvPolynomial.eval x q ≠ 0 →
        MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  have hex : ∃ e, p.coeff e ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hp
    ext e
    exact hh e
  obtain ⟨e,he⟩ := hex
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K he
  refine ⟨coefficientFunctional φ p,?_,coefficientFunctional_degree_le φ p,?_⟩
  · intro h
    have hh := congrArg (MvPolynomial.coeff e) h
    rw [coefficientFunctional_coeff,hφ,MvPolynomial.coeff_zero] at hh
    exact one_ne_zero hh
  · intro x hx hpx
    rw [coefficientFunctional_eval,hpx,map_zero] at hx
    exact hx rfl

lemma exists_base_point_eval_ne_zero {K E σ : Type} [Field K] [Infinite K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  obtain ⟨q,hq,hdegree,hgood⟩ := exists_base_coefficient_certificate (K := K) p hp
  have hex : ∃ x : σ → K, MvPolynomial.eval x q ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hq
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  obtain ⟨x,hx⟩ := hex
  exact ⟨x,hgood x hx⟩

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma coefficientFunctional_add {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p q : MvPolynomial σ E) :
    coefficientFunctional φ (p+q)=coefficientFunctional φ p+coefficientFunctional φ q := by
  ext d
  simp only [coefficientFunctional_coeff,coeff_add,map_add]
lemma coefficientFunctional_monomial {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (d : σ →₀ ℕ) (c : E) :
    coefficientFunctional φ (monomial d c)=monomial d (φ c) := by
  classical
  ext e
  simp only [coefficientFunctional_coeff,coeff_monomial]
  split_ifs <;> simp only [map_zero]
lemma coefficientFunctional_mul_map {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (q : MvPolynomial σ K) :
    coefficientFunctional φ (p*MvPolynomial.map (algebraMap K E) q)=
      coefficientFunctional φ p*q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_mul,coefficientFunctional_add,h₁,h₂]
  | monomial d c =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      simp only [map_add,mul_add,coefficientFunctional_add,h₁,h₂]
    | monomial e a =>
      simp only [MvPolynomial.map_monomial,monomial_mul,coefficientFunctional_monomial]
      congr 1
      have h := φ.map_smul a c
      simpa only [Algebra.smul_def,smul_eq_mul,mul_comm,Algebra.algebraMap_self,RingHom.id_apply] using h
lemma coefficientFunctional_C {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (c : E) :
    coefficientFunctional φ (MvPolynomial.C c : MvPolynomial σ E)=MvPolynomial.C (φ c) := by
  exact coefficientFunctional_monomial φ 0 c
lemma coefficientFunctional_substitution {K E σ τ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (F : σ → MvPolynomial τ K) (p : MvPolynomial σ E) :
    coefficientFunctional φ
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.map (algebraMap K E) (F i)) p)=
      MvPolynomial.eval₂Hom MvPolynomial.C F (coefficientFunctional φ p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C,coefficientFunctional_C]
  | add p q hp hq => simp only [map_add,coefficientFunctional_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,eval₂Hom_X',coefficientFunctional_mul_map,hp]
    rw [show p*X i=p*MvPolynomial.map (algebraMap K E) (X i) by rw [map_X],
      coefficientFunctional_mul_map,map_mul,eval₂Hom_X']
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma origin_image_closure_iff_relations {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine K m) ∈ imageClosure F ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  unfold imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma polynomial_image_evaluate_base_change {K E : Type} [Field K] [Field E]
    (f : K →+* E) {n m : ℕ} (F : PolynomialMap K n m) (x : Affine K n) :
    evaluate (fun i => MvPolynomial.map f (F i)) (fun j => f (x j))=
      fun i => f (evaluate F x i) := by
  funext i
  simp only [evaluate,MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp f x (F i)).symm

lemma origin_image_closure_over_extension_iff_base_relations {K E : Type}
    [Field K] [Field E] [Infinite E] [Algebra K E] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  classical
  let f := algebraMap K E
  let G : PolynomialMap E n m := fun i => MvPolynomial.map f (F i)
  rw [origin_image_closure_iff_relations]
  constructor
  · intro h p hp
    have hMapped : MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.map f p)=0 := by
      have he := MvPolynomial.map_eval₂ f F p
      change MvPolynomial.map f (MvPolynomial.eval₂Hom MvPolynomial.C F p)=
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.map f p) at he
      rw [←he,hp,map_zero]
    have hz := h (MvPolynomial.map f p) hMapped
    apply f.injective
    have he := MvPolynomial.eval₂_comp f (0 : Affine K m) p
    have hfZero : f ∘ (0 : Affine K m)=(0 : Affine E m) := by
      funext j
      exact map_zero f
    rw [hfZero] at he
    rw [MvPolynomial.eval_map,←he] at hz
    simpa only [map_zero] using hz
  · intro h p hp
    by_contra hz
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hz
    let q : Polynomials K m := coefficientFunctional φ p
    have hSub : MvPolynomial.eval₂Hom MvPolynomial.C F q=0 := by
      have he := coefficientFunctional_substitution φ F p
      rw [hp] at he
      rw [←he]
      ext d
      simp only [coefficientFunctional_coeff,coeff_zero,map_zero]
    have hq := h q hSub
    have hZero : (fun j : Fin m => algebraMap K E ((0 : Affine K m) j))=(0 : Affine E m) := by
      funext j
      exact map_zero _
    rw [show q=coefficientFunctional φ p from rfl,coefficientFunctional_eval,hZero,hφ] at hq
    exact one_ne_zero hq

lemma origin_image_closure_base_extension {K E : Type} [Field K] [Infinite K]
    [Field E] [Infinite E] [Algebra K E] {n m : ℕ} (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      (0 : Affine K m) ∈ imageClosure F :=
  (origin_image_closure_over_extension_iff_base_relations F).trans
    (origin_image_closure_iff_relations F).symm
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution {K E : Type}
    [Field K] [Field E] [Infinite E] [Algebra K E] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  exact origin_image_closure_over_extension_iff_base_relations F
