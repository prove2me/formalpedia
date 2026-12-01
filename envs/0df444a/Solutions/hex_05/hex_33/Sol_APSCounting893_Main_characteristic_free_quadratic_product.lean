-- Prove2me | solution 1 for APSCounting893.Main.characteristic_free_quadratic_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:06:45.144263+00:00
-- url     : https://prove2.me/submissions/ac21d47a-84f5-4525-8d8f-bf254242b9e0

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib
import Theorems.hex_aa.hex_b7.Thm_APSCounting893_Main_characteristic_free_resultant_root_criterion
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma homogeneous_resultant_zero_iff_any_characteristic {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0<d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i)) :
    homogeneousResultant d G=0 ↔
      ∃ x : Fin (n+1) → K,x≠0 ∧ ∀ i,MvPolynomial.eval x (G i)=0 := by
  exact characteristic_free_resultant_root_criterion d hd (universalResultant d)
    (Classical.epsilon_spec (normalized_resultant_foundation d hd).1) G hG
end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma homogeneous_resultant_last_zero_iff_any_characteristic {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) K) (hG : ∀ i, (G i).IsHomogeneous (d i))
    (H : MvPolynomial (Fin (n+1)) K) (hH : H.IsHomogeneous 2) :
    homogeneousResultant (Fin.lastCases 2 d) (Fin.lastCases H G) = 0 ↔
      ∃ x : Fin (n+1) → K, x ≠ 0 ∧ (∀ i, MvPolynomial.eval x (G i) = 0) ∧ MvPolynomial.eval x H = 0 := by
  have hdeg (i : Fin (n+1)) : 0 < Fin.lastCases 2 d i := by
    refine Fin.lastCases (by simp) (fun i => ?_) i
    simpa using hd i
  have hhom (i : Fin (n+1)) : (Fin.lastCases H G i : MvPolynomial (Fin (n+1)) K).IsHomogeneous (Fin.lastCases 2 d i : ℕ) := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hH
    · simpa using hG i
  rw [homogeneous_resultant_zero_iff_any_characteristic _ hdeg _ hhom]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  constructor
  · intro hall
    exact ⟨fun i => by simpa using hall i.castSucc,by simpa using hall (Fin.last n)⟩
  · rintro ⟨hgs,hhs⟩ i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hhs
    · simpa using hgs i

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
lemma finite_field_lifted_resultant_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (g : Polynomial ℤ) (hMonic : g.Monic)
    (hLift : g.map (Int.castRingHom (ZMod p))=f)
    (n : ℕ) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) (Polynomial ℤ)) :
    let κ : Polynomial ℤ →+* AdjoinRoot f :=
      Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
    κ ((homogeneousResultant d G) %ₘ g)=
      homogeneousResultant d (fun i => MvPolynomial.map κ (G i)) ∧
      ((homogeneousResultant d G) %ₘ g).natDegree<g.natDegree := by
  classical
  dsimp only
  let κ : Polynomial ℤ →+* (AdjoinRoot f) :=
    Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
  have hComposition : (AdjoinRoot.of f).comp
      (Int.castRingHom (ZMod p))=Int.castRingHom (AdjoinRoot f) := by
    ext z
    simp
  have hgRoot : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f) g=0 := by
    rw [←hComposition,←Polynomial.eval₂_map,hLift]
    exact AdjoinRoot.eval₂_root f
  have hRemainder := Polynomial.eval₂_modByMonic_eq_self_of_root
    (p:=homogeneousResultant d G) hgRoot
  refine ⟨hRemainder.trans (resultant_map_any_ring κ d G),?_⟩
  apply Polynomial.natDegree_modByMonic_lt _ hMonic
  intro hgOne
  rw [hgOne,Polynomial.map_one] at hLift
  apply hf.not_isUnit
  rw [←hLift]
  exact isUnit_one
end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
namespace APSCounting893.Main

lemma homogeneousComponent_mul_homogeneous {K : Type*} [CommSemiring K] {σ : Type*}
    (p f : MvPolynomial σ K) {d D : ℕ} (hf : f.IsHomogeneous d) (hD : d ≤ D) :
    homogeneousComponent D (p * f) = homogeneousComponent (D-d) p * f := by
  classical
  letI := MvPolynomial.gradedAlgebra (σ := σ) (R := K)
  have hh := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (MvPolynomial.homogeneousSubmodule σ K) (a := p) hf hD
  change (MvPolynomial.decomposition.decompose' (p*f) D : MvPolynomial σ K) =
    (MvPolynomial.decomposition.decompose' p (D-d) : MvPolynomial σ K) * f at hh
  simpa only [MvPolynomial.decomposition.decompose'_apply] using hh

lemma coordinate_power_mem_of_no_projective_root {K : Type*} [Field K] [IsAlgClosed K]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K)
    (hroot : ∀ x : Fin n → K, (∀ i, MvPolynomial.eval x (f i) = 0) → x = 0)
    (j : Fin n) : ∃ N : ℕ, 0 < N ∧ MvPolynomial.X j ^ N ∈ Ideal.span (Set.range f) := by
  classical
  let I := Ideal.span (Set.range f)
  have hr : MvPolynomial.X j ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hz : x = 0 := hroot x (fun i => by
      simpa only [MvPolynomial.aeval_eq_eval] using hx (f i) (Ideal.subset_span ⟨i, rfl⟩))
    simp [hz]
  obtain ⟨N, hN⟩ := hr
  exact ⟨N+1, Nat.succ_pos _, by
    rw [pow_succ]
    exact I.mul_mem_right _ hN⟩

lemma large_monomial_mem_of_coordinate_powers {K : Type*} [CommSemiring K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (N : Fin n → ℕ)
    (hN : ∀ i, 0 < N i ∧ MvPolynomial.X i ^ N i ∈ I)
    (e : Fin n →₀ ℕ) (he : (∑ i, (N i - 1)) < e.degree) :
    MvPolynomial.monomial e (1 : K) ∈ I := by
  classical
  have hi : ∃ i, N i ≤ e i := by
    by_contra h
    push Not at h
    have hh : (∑ i, e i) ≤ ∑ i, (N i - 1) :=
      Finset.sum_le_sum (fun i _ => by have := h i; omega)
    rw [Finsupp.degree_eq_sum] at he
    omega
  obtain ⟨i, hi⟩ := hi
  have hle : Finsupp.single i (N i) ≤ e := Finsupp.single_le_iff.mpr hi
  have hm : MvPolynomial.monomial e (1 : K) =
      MvPolynomial.monomial (e - Finsupp.single i (N i)) 1 * MvPolynomial.X i ^ N i := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      tsub_add_cancel_of_le hle, one_mul]
  rw [hm]
  exact I.mul_mem_left _ (hN i).2

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
namespace APSCounting893.Main

abbrev DegreeMonomial (n D : ℕ) := {e : Fin n →₀ ℕ // e.degree = D}

instance degreeMonomial_finite (n D : ℕ) : Finite (DegreeMonomial n D) := by
  apply Finite.of_injective
    (fun e : DegreeMonomial n D => fun i : Fin n =>
      (⟨e.1 i, Nat.lt_succ_of_le (by
        have h := Finsupp.le_degree i e.1
        rw [e.2] at h
        exact h)⟩ : Fin (D+1)))
  intro a b h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact congrArg Fin.val (congrFun h i)

noncomputable instance degreeMonomial_fintype (n D : ℕ) : Fintype (DegreeMonomial n D) :=
  Fintype.ofFinite _

lemma homogeneous_sum_monomials {K : Type*} [CommSemiring K] {n D : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous D) :
    p = ∑ e : DegreeMonomial n D, MvPolynomial.monomial e.1 (p.coeff e.1) := by
  classical
  ext a
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases ha : a.degree = D
  · let a' : DegreeMonomial n D := ⟨a,ha⟩
    rw [Finset.sum_eq_single a']
    · simp [a']
    · intro b hb hba
      have hb : a ≠ b.1 := by
        intro heq
        apply hba
        exact Subtype.ext heq.symm
      simp [Ne.symm hb]
    · simp
  · rw [hp.coeff_eq_zero ha]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hab : a ≠ b.1 := by intro h; exact ha (h ▸ b.2)
    simp [Ne.symm hab]

lemma eval₂_homogeneous_sum {K R : Type*} [CommSemiring K] [CommSemiring R]
    {n D : ℕ} (f : K →+* R) (x : Fin n → R)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous D) :
    MvPolynomial.eval₂ f x p =
      ∑ e : DegreeMonomial n D, f (p.coeff e.1) * ∏ i : Fin n, x i ^ e.1 i := by
  classical
  conv_lhs => rw [homogeneous_sum_monomials p hp]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => by simp)

end APSCounting893.Main
end Component_4

section Component_5

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def quadraticEvaluationVector {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) : DegreeMonomial (n+1) 2 →₀ K :=
  Finsupp.equivFunOnFinite.symm (fun e => e.1.prod (fun j k => (Fin.cons 1 x : Fin (n+1) → K) j ^ k))

noncomputable def quadraticEvaluationLinearForm {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) : MvPolynomial (DegreeMonomial (n+1) 2) K :=
  MvPolynomial.sumSMulX (quadraticEvaluationVector x)

lemma quadraticEvaluationLinearForm_coeff {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) (e : DegreeMonomial (n+1) 2) :
    (quadraticEvaluationLinearForm x).coeff (Finsupp.single e 1) =
      e.1.prod (fun j k => (Fin.cons 1 x : Fin (n+1) → K) j ^ k) := by
  rw [quadraticEvaluationLinearForm,MvPolynomial.coeff_sumSMulX]
  simp [quadraticEvaluationVector]

lemma quadraticEvaluationLinearForm_irreducible {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) : Irreducible (quadraticEvaluationLinearForm x) := by
  classical
  let e0 : DegreeMonomial (n+1) 2 := ⟨Finsupp.single 0 2,by simp⟩
  have h0 : quadraticEvaluationVector x e0 = 1 := by simp [quadraticEvaluationVector,e0,Finsupp.single_apply,Fin.prod_univ_succ]
  apply MvPolynomial.irreducible_sumSMulX
  · exact ⟨e0,Finsupp.mem_support_iff.mpr (by rw [h0]; exact one_ne_zero)⟩
  · intro r hr
    exact isUnit_of_dvd_one (by rw [← h0]; exact hr e0)

lemma associated_of_unit_coefficient_eq {K σ : Type} [Field K]
    (p q : MvPolynomial σ K) (e : σ →₀ ℕ) (hp : p.coeff e = 1) (hq : q.coeff e = 1)
    (hassoc : Associated p q) : p = q := by
  obtain ⟨u,hu⟩ := hassoc
  have hdeg := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  let c := MvPolynomial.coeff 0 (u : MvPolynomial σ K)
  change (u : MvPolynomial σ K) = MvPolynomial.C c at hC
  have he : p * MvPolynomial.C c = q := by rw [hC] at hu; exact hu
  have hc : c = 1 := by
    have hh := congrArg (MvPolynomial.coeff e) he
    rw [mul_comm p,MvPolynomial.coeff_C_mul,hp,hq,mul_one] at hh
    exact hh
  simpa only [hc,MvPolynomial.C_1,mul_one] using he

lemma quadraticEvaluationLinearForm_associated_injective {K : Type} [Field K] {n : ℕ}
    (x y : Fin n → K)
    (h : Associated (quadraticEvaluationLinearForm x) (quadraticEvaluationLinearForm y)) : x = y := by
  classical
  let e0 : DegreeMonomial (n+1) 2 := ⟨Finsupp.single 0 2,by simp⟩
  have hx : (quadraticEvaluationLinearForm x).coeff (Finsupp.single e0 1) = 1 := by
    rw [quadraticEvaluationLinearForm_coeff]
    simp [e0]
  have hy : (quadraticEvaluationLinearForm y).coeff (Finsupp.single e0 1) = 1 := by
    rw [quadraticEvaluationLinearForm_coeff]
    simp [e0]
  have he := associated_of_unit_coefficient_eq _ _ _ hx hy h
  funext j
  let ej : DegreeMonomial (n+1) 2 := ⟨Finsupp.single 0 1 + Finsupp.single j.succ 1,by simp⟩
  have hh := congrArg (MvPolynomial.coeff (Finsupp.single ej 1)) he
  rw [quadraticEvaluationLinearForm_coeff,quadraticEvaluationLinearForm_coeff] at hh
  have hp (z : Fin n → K) : ej.1.prod (fun k l => (Fin.cons 1 z : Fin (n+1) → K) k ^ l) = z j := by
    dsimp only [ej]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp
  simpa only [hp] using hh

end APSCounting893.Main
end Component_5

section Component_6

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def genericQuadraticForm (K : Type) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n+1)) (MvPolynomial (DegreeMonomial (n+1) 2) K) :=
  ∑ e : DegreeMonomial (n+1) 2, MvPolynomial.monomial e.1 (MvPolynomial.X e)

noncomputable def quadraticForm {K : Type} [CommRing K] {n : ℕ}
    (a : DegreeMonomial (n+1) 2 → K) : MvPolynomial (Fin (n+1)) K :=
  ∑ e : DegreeMonomial (n+1) 2, MvPolynomial.monomial e.1 (a e)

lemma genericQuadraticForm_homogeneous {K : Type} [CommRing K] (n : ℕ) :
    (genericQuadraticForm K n).IsHomogeneous 2 := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  exact MvPolynomial.isHomogeneous_monomial _ e.2

lemma quadraticForm_homogeneous {K : Type} [CommRing K] {n : ℕ}
    (a : DegreeMonomial (n+1) 2 → K) : (quadraticForm a).IsHomogeneous 2 := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  exact MvPolynomial.isHomogeneous_monomial _ e.2

lemma genericQuadraticForm_specialization {K : Type} [CommRing K] {n : ℕ}
    (a : DegreeMonomial (n+1) 2 → K) :
    MvPolynomial.map (MvPolynomial.eval a) (genericQuadraticForm K n) = quadraticForm a := by
  simp only [genericQuadraticForm,quadraticForm,map_sum,MvPolynomial.map_monomial,MvPolynomial.eval_X]

lemma quadraticForm_coefficients {K : Type} [CommRing K] {n : ℕ}
    (H : MvPolynomial (Fin (n+1)) K) (hH : H.IsHomogeneous 2) :
    quadraticForm (fun e : DegreeMonomial (n+1) 2 => H.coeff e.1) = H :=
  (homogeneous_sum_monomials H hH).symm

lemma quadraticEvaluationLinearForm_eval {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) (a : DegreeMonomial (n+1) 2 → K) :
    MvPolynomial.eval a (quadraticEvaluationLinearForm x) =
      MvPolynomial.eval (Fin.cons 1 x) (quadraticForm a) := by
  classical
  simp only [quadraticEvaluationLinearForm,MvPolynomial.sumSMulX,Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype (quadraticEvaluationVector x) (fun i c => c • MvPolynomial.X i) (fun _ => zero_smul K _)]
  simp only [map_sum,MvPolynomial.smul_eval,MvPolynomial.eval_X,quadraticForm,
    MvPolynomial.eval_sum,MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro e he
  have hv : quadraticEvaluationVector x e =
      e.1.prod (fun j k => (Fin.cons 1 x : Fin (n+1) → K) j ^ k) := by
    simp [quadraticEvaluationVector]
  rw [hv,mul_comm]

lemma quadraticEvaluationLinearForm_eval_coefficients {K : Type} [Field K] {n : ℕ}
    (x : Fin n → K) (H : MvPolynomial (Fin (n+1)) K) (hH : H.IsHomogeneous 2) :
    MvPolynomial.eval (fun e : DegreeMonomial (n+1) 2 => H.coeff e.1) (quadraticEvaluationLinearForm x) =
      MvPolynomial.eval (Fin.cons 1 x) H := by
  rw [quadraticEvaluationLinearForm_eval,quadraticForm_coefficients H hH]

lemma quadraticForm_pure_zero {K : Type} [CommRing K] {n : ℕ} :
    quadraticForm (fun e : DegreeMonomial (n+1) 2 => if e.1 = Finsupp.single 0 2 then (1 : K) else 0) =
      MvPolynomial.X (0 : Fin (n+1)) ^ 2 := by
  classical
  let e0 : DegreeMonomial (n+1) 2 := ⟨Finsupp.single 0 2,by simp⟩
  unfold quadraticForm
  rw [Finset.sum_eq_single e0]
  · simp [e0,MvPolynomial.X_pow_eq_monomial]
  · intro e he hne
    have hh : e.1 ≠ Finsupp.single 0 2 := by intro h; exact hne (Subtype.ext h)
    simp [hh]
  · simp

end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators
namespace APSCounting893.Main

lemma associated_finite_factor_powers {A ι : Type} [CommMonoidWithZero A] [UniqueFactorizationMonoid A]
    (S : Finset ι) (L : ι → A) (p : A) (hp : p ≠ 0)
    (hfactors : ∀ q : A, Irreducible q → q ∣ p → ∃ z ∈ S, Associated q (L z)) :
    ∃ μ : ι → ℕ, Associated p (∏ z ∈ S, L z ^ μ z) := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit p hu =>
    refine ⟨fun _ => 0,?_⟩
    simpa only [pow_zero,Finset.prod_const_one] using (show Associated p 1 from associated_one_iff_isUnit.mpr hu)
  | mul a q ha hq ih =>
    obtain ⟨z,hz,hzq⟩ := hfactors q hq (dvd_mul_right q a)
    have haFactors (r : A) (hr : Irreducible r) (hra : r ∣ a) :
        ∃ z ∈ S, Associated r (L z) := hfactors r hr (hra.trans (dvd_mul_left a q))
    obtain ⟨μ,hμ⟩ := ih ha haFactors
    let ν : ι → ℕ := fun j => μ j + if j = z then 1 else 0
    refine ⟨ν,?_⟩
    have hprod : (∏ j ∈ S, L j ^ ν j) = L z * (∏ j ∈ S, L j ^ μ j) := by
      simp only [ν,pow_add,Finset.prod_mul_distrib]
      simp [hz,mul_comm]
    rw [hprod]
    exact Associated.mul_mul hzq hμ

lemma associated_positive_finite_factor_powers {A ι : Type} [CommMonoidWithZero A]
    [UniqueFactorizationMonoid A] [Nontrivial A]
    (S : Finset ι) (L : ι → A) (hL : ∀ z ∈ S, Irreducible (L z))
    (hpair : ∀ z ∈ S, ∀ w ∈ S, Associated (L z) (L w) → z = w)
    (p : A) (hp : p ≠ 0)
    (hdiv : ∀ z ∈ S, L z ∣ p)
    (hfactors : ∀ q : A, Irreducible q → q ∣ p → ∃ z ∈ S, Associated q (L z)) :
    ∃ μ : ι → ℕ, (∀ z ∈ S, 0 < μ z) ∧ Associated p (∏ z ∈ S, L z ^ μ z) := by
  classical
  obtain ⟨μ,hμ⟩ := associated_finite_factor_powers S L p hp hfactors
  refine ⟨μ,?_,hμ⟩
  intro z hz
  by_contra hzero
  have hμz : μ z = 0 := by omega
  have hd : L z ∣ ∏ w ∈ S, L w ^ μ w := hμ.dvd_iff_dvd_right.mp (hdiv z hz)
  obtain ⟨w,hw,hdw⟩ := (hL z hz).prime.dvd_finsetProd_iff (fun w => L w ^ μ w) |>.mp hd
  have hdL : L z ∣ L w := (hL z hz).prime.dvd_of_dvd_pow hdw
  have hzw : z = w := hpair z hz w hw ((hL z hz).associated_of_dvd (hL w hw) hdL)
  subst w
  rw [hμz,pow_zero] at hdw
  exact (hL z hz).not_isUnit (isUnit_of_dvd_one hdw)

end APSCounting893.Main
end Component_7

section Component_8

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma irreducible_dvd_of_zero_locus_inclusion {K σ : Type} [Field K] [IsAlgClosed K] [Finite σ]
    (q p : MvPolynomial σ K) (hq : Irreducible q)
    (hv : ∀ x : σ → K, MvPolynomial.eval x q = 0 → MvPolynomial.eval x p = 0) : q ∣ p := by
  haveI : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  have hp : p ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (Ideal.span {q})) := by
    intro x hx
    apply hv x
    have hh := hx q (Ideal.subset_span (Set.mem_singleton q))
    simpa only [MvPolynomial.aeval_eq_eval] using hh
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,Ideal.mem_span_singleton] at hp
  exact hp

lemma polynomial_factors_of_finite_irreducible_zero_locus {K σ ι : Type}
    [Field K] [IsAlgClosed K] [Finite σ]
    (S : Finset ι) (L : ι → MvPolynomial σ K) (hL : ∀ z ∈ S, Irreducible (L z))
    (hpair : ∀ z ∈ S, ∀ w ∈ S, Associated (L z) (L w) → z = w)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hzero : ∀ x : σ → K, MvPolynomial.eval x p = 0 ↔ ∃ z ∈ S, MvPolynomial.eval x (L z) = 0) :
    ∃ (μ : ι → ℕ) (c : K), c ≠ 0 ∧ (∀ z ∈ S, 0 < μ z) ∧
      p = MvPolynomial.C c * ∏ z ∈ S, L z ^ μ z := by
  classical
  have hdiv (z : ι) (hz : z ∈ S) : L z ∣ p :=
    irreducible_dvd_of_zero_locus_inclusion (L z) p (hL z hz)
      (fun x hx => (hzero x).mpr ⟨z,hz,hx⟩)
  have hfactors (q : MvPolynomial σ K) (hq : Irreducible q) (hqp : q ∣ p) :
      ∃ z ∈ S, Associated q (L z) := by
    have hprod : q ∣ ∏ z ∈ S, L z := irreducible_dvd_of_zero_locus_inclusion q _ hq (by
      intro x hx
      have hpx : MvPolynomial.eval x p = 0 := by
        obtain ⟨a,rfl⟩ := hqp
        rw [map_mul,hx,zero_mul]
      obtain ⟨z,hz,hzx⟩ := (hzero x).mp hpx
      rw [map_prod]
      exact Finset.prod_eq_zero hz hzx)
    obtain ⟨z,hz,hqz⟩ := (hq.prime.dvd_finsetProd_iff L).mp hprod
    exact ⟨z,hz,hq.associated_of_dvd (hL z hz) hqz⟩
  obtain ⟨μ,hμ,hassoc⟩ := associated_positive_finite_factor_powers S L hL hpair p hp hdiv hfactors
  obtain ⟨u,hu⟩ := hassoc.symm
  have hunit : IsUnit (u : MvPolynomial σ K) := u.isUnit
  have hdegree := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hunit).2
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree
  let c : K := MvPolynomial.coeff 0 (u : MvPolynomial σ K)
  have hc : c ≠ 0 := by
    intro hc
    have hu0 : (u : MvPolynomial σ K) = 0 := by
      rw [hC]
      change MvPolynomial.C c = 0
      rw [hc,map_zero]
    exact u.ne_zero hu0
  refine ⟨μ,c,hc,hμ,?_⟩
  rw [← hu,hC,mul_comm]

end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma eval_homogenize_monomial {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (z : Fin (n + 1) → K) (e : Fin n →₀ ℕ) (c : R) (d : ℕ) :
    MvPolynomial.eval₂ f z (MvPolynomial.monomial
      (Finsupp.single 0 (d - e.sum (fun _ k => k)) + e.mapDomain Fin.succ) c) =
    f c * z 0 ^ (d - e.sum (fun _ k => k)) * e.prod (fun i k => z i.succ ^ k) := by
  classical
  rw [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [Finsupp.prod_single_index (h := fun i k => z i ^ k) (pow_zero (z 0))]
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

lemma finsupp_prod_scaled {K : Type} [Field K] {n : ℕ}
    (e : Fin n →₀ ℕ) (a : K) (x : Fin n → K) :
    e.prod (fun i k => (a * x i) ^ k) =
      a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k) := by
  classical
  rw [e.prod_fintype _ (fun _ => pow_zero _), e.prod_fintype _ (fun _ => pow_zero _),
    e.sum_fintype _ (fun _ => rfl)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

lemma eval_homogenize_scaled {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (a : K) (x : Fin n → K) :
    MvPolynomial.eval₂ f (Fin.cases a (fun i => a * x i)) (homogenizeAll d p) =
      a ^ d * MvPolynomial.eval₂ f x p := by
  classical
  rw [homogenizeAll, MvPolynomial.eval₂_sum]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_homogenize_monomial]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [finsupp_prod_scaled]
  have hedeg : e.sum (fun _ k => k) ≤ d := (MvPolynomial.le_totalDegree he).trans hd
  have hpow : a ^ (d - e.sum (fun _ k => k)) * a ^ e.sum (fun _ k => k) = a ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hedeg]
  calc
    f (p.coeff e) * a ^ (d - e.sum (fun _ k => k)) *
        (a ^ e.sum (fun _ k => k) * e.prod (fun i k => x i ^ k)) =
      (a ^ (d - e.sum (fun _ k => k)) * a ^ e.sum (fun _ k => k)) *
        (f (p.coeff e) * e.prod (fun i k => x i ^ k)) := by ring
    _ = _ := by rw [hpow]; rfl

lemma eval_homogenize_dehomogenize {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (z : Fin (n + 1) → K) (hz : z 0 ≠ 0) :
    MvPolynomial.eval₂ f z (homogenizeAll d p) =
      z 0 ^ d * MvPolynomial.eval₂ f (fun i => z i.succ / z 0) p := by
  have heq : Fin.cases (z 0) (fun i => z 0 * (z i.succ / z 0)) = z := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [hz, mul_div_cancel₀, mul_comm]
  simpa only [heq] using eval_homogenize_scaled f p d hd (z 0) (fun i => z i.succ / z 0)

end APSCounting893.Main
end Component_9

section Component_10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma projectiveRepresentative_rescaling {K : Type} [Field K] {n : ℕ}
    (z : Fin n → K) (hz : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ projectiveRepresentative z = a • z := by
  classical
  have hS : (Finset.univ.filter (fun i : Fin n => z i ≠ 0)).Nonempty := by
    by_contra h
    apply hz
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := (Finset.univ.filter (fun i : Fin n => z i ≠ 0)).min' hS
  have hj : z j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  refine ⟨(z j)⁻¹, inv_ne_zero hj, ?_⟩
  rw [projectiveRepresentative, dif_pos hS]
  funext i
  simp only [div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

lemma projectiveRepresentative_ne_zero {K : Type} [Field K] {n : ℕ}
    (z : Fin n → K) (hz : z ≠ 0) : projectiveRepresentative z ≠ 0 := by
  obtain ⟨a, ha, he⟩ := projectiveRepresentative_rescaling z hz
  rw [he]
  exact smul_ne_zero ha hz

lemma homogenizeAll_homogeneous {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (homogenizeAll d p).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply MvPolynomial.isHomogeneous_monomial
  rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain, Finsupp.degree_eq_sum]
  have hsum : (∑ i : Fin n, e i) = e.sum (fun _ k => k) :=
    (e.sum_fintype (fun _ k => k) (fun _ => rfl)).symm
  rw [hsum]
  exact Nat.sub_add_cancel ((MvPolynomial.le_totalDegree he).trans hd)

lemma homogeneous_eval₂_scaled {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* K) (a : K) (z : Fin n → K) :
    MvPolynomial.eval₂ f (fun i => a * z i) p = a ^ d * MvPolynomial.eval₂ f z p := by
  classical
  conv_lhs => rw [MvPolynomial.eval₂_eq]
  conv_rhs => rw [MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  change f (p.coeff e) * e.prod (fun i k => (a * z i) ^ k) =
    a ^ d * (f (p.coeff e) * e.prod (fun i k => z i ^ k))
  rw [finsupp_prod_scaled]
  have hd := hp.degree_eq_sum_deg_support he
  change d = e.sum (fun _ k => k) at hd
  rw [← hd]
  ring

lemma homogeneous_root_projectiveRepresentative {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : R →+* K) (z : Fin n → K) (hz : z ≠ 0) (hroot : MvPolynomial.eval₂ f z p = 0) :
    MvPolynomial.eval₂ f (projectiveRepresentative z) p = 0 := by
  obtain ⟨a, ha, he⟩ := projectiveRepresentative_rescaling z hz
  rw [he]
  change MvPolynomial.eval₂ f (fun i => a * z i) p = 0
  rw [homogeneous_eval₂_scaled p d hp f a z, hroot, mul_zero]

end APSCounting893.Main
end Component_10

section Component_11

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def characteristicFreeQuadraticResultant {K : Type} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin (n+1)) K) :
    MvPolynomial (DegreeMonomial (n+1) 2) K :=
  homogeneousResultant (Fin.lastCases 2 d) (Fin.lastCases (genericQuadraticForm K n)
    (fun i => MvPolynomial.map MvPolynomial.C (G i)))

lemma characteristicFreeQuadraticResultant_specialization {K : Type} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin (n+1)) K)
    (a : DegreeMonomial (n+1) 2 → K) :
    MvPolynomial.eval a (characteristicFreeQuadraticResultant d G) =
      homogeneousResultant (Fin.lastCases 2 d) (Fin.lastCases (quadraticForm a) G) := by
  unfold characteristicFreeQuadraticResultant
  rw [resultant_map_any_ring]
  apply congrArg (homogeneousResultant (Fin.lastCases 2 d))
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.lastCases_last,genericQuadraticForm_specialization]
  · simp only [Fin.lastCases_castSucc]
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map,MvPolynomial.eval_C]

lemma characteristicFreeQuadraticResultant_zero_iff_affine {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) K) (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ z : Fin (n+1) → K, z 0 = 0 → (∀ i, MvPolynomial.eval z (G i) = 0) → z = 0)
    (S : Finset (Fin n → K)) (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0})
    (a : DegreeMonomial (n+1) 2 → K) :
    MvPolynomial.eval a (characteristicFreeQuadraticResultant d G) = 0 ↔
      ∃ x ∈ S, MvPolynomial.eval a (quadraticEvaluationLinearForm x) = 0 := by
  classical
  rw [characteristicFreeQuadraticResultant_specialization,homogeneous_resultant_last_zero_iff_any_characteristic d hd G hG _ (quadraticForm_homogeneous a)]
  constructor
  · rintro ⟨z,hz,hGs,hHa⟩
    have hz0 : z 0 ≠ 0 := by intro h; exact hz (hnoInf z h hGs)
    let x : Fin n → K := fun j => (z 0)⁻¹ * z j.succ
    have hpoint : (Fin.cons 1 x : Fin (n+1) → K) = fun j => (z 0)⁻¹ * z j := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hz0]
      · rfl
    have hrootx (i : Fin n) : MvPolynomial.eval (Fin.cons 1 x) (G i) = 0 := by
      change MvPolynomial.eval₂ (RingHom.id K) (Fin.cons 1 x) (G i) = 0
      rw [hpoint,homogeneous_eval₂_scaled _ _ (hG i),MvPolynomial.eval₂_id,hGs i,mul_zero]
    have hxin : x ∈ S := by
      change x ∈ (S : Set _)
      rw [hS]
      exact hrootx
    refine ⟨x,hxin,?_⟩
    rw [quadraticEvaluationLinearForm_eval]
    change MvPolynomial.eval₂ (RingHom.id K) (Fin.cons 1 x) (quadraticForm a) = 0
    rw [hpoint,homogeneous_eval₂_scaled _ _ (quadraticForm_homogeneous a),MvPolynomial.eval₂_id,hHa,mul_zero]
  · rintro ⟨x,hx,hHa⟩
    have hrootx : ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0 := by
      have hh : x ∈ (S : Set _) := hx
      rw [hS] at hh
      exact hh
    refine ⟨Fin.cons 1 x,?_,hrootx,?_⟩
    · intro hh
      have h0 := congrFun hh 0
      simpa using h0
    · rwa [quadraticEvaluationLinearForm_eval] at hHa

lemma characteristicFreeQuadraticResultant_factorization {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) K) (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ z : Fin (n+1) → K, z 0 = 0 → (∀ i, MvPolynomial.eval z (G i) = 0) → z = 0)
    (S : Finset (Fin n → K)) (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    ∃ (μ : (Fin n → K) → ℕ) (c : K), c ≠ 0 ∧ (∀ x ∈ S, 0 < μ x) ∧
      characteristicFreeQuadraticResultant d G = MvPolynomial.C c * ∏ x ∈ S, quadraticEvaluationLinearForm x ^ μ x := by
  classical
  have hzero := characteristicFreeQuadraticResultant_zero_iff_affine d hd G hG hnoInf S hS
  have hp : characteristicFreeQuadraticResultant d G ≠ 0 := by
    intro hp
    let a : DegreeMonomial (n+1) 2 → K := fun e => if e.1 = Finsupp.single 0 2 then 1 else 0
    obtain ⟨x,hx,hh⟩ := (hzero a).mp (by rw [hp,map_zero])
    rw [quadraticEvaluationLinearForm_eval,quadraticForm_pure_zero] at hh
    simpa using hh
  exact polynomial_factors_of_finite_irreducible_zero_locus S quadraticEvaluationLinearForm
    (fun x hx => quadraticEvaluationLinearForm_irreducible x)
    (fun x hx y hy h => quadraticEvaluationLinearForm_associated_injective x y h)
    (characteristicFreeQuadraticResultant d G) hp hzero

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma quadratic_evaluation_linear_form_scalar_change {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n : ℕ} (x : Fin n → K)
    (H : MvPolynomial (Fin (n+1)) A) (hH:H.IsHomogeneous 2) :
    MvPolynomial.eval₂ (algebraMap K A)
      (fun e : DegreeMonomial (n+1) 2=>H.coeff e.1) (quadraticEvaluationLinearForm x)=
      MvPolynomial.eval (fun j=>algebraMap K A ((Fin.cons (1:K) x : Fin (n+1) → K) j)) H := by
  classical
  change _=MvPolynomial.eval₂ (RingHom.id A)
    (fun j=>algebraMap K A ((Fin.cons (1:K) x : Fin (n+1) → K) j)) H
  rw [eval₂_homogeneous_sum (RingHom.id A) _ H hH]
  simp only [RingHom.id_apply]
  unfold quadraticEvaluationLinearForm MvPolynomial.sumSMulX
  rw [Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype (quadraticEvaluationVector x)
    (fun i c=>c • MvPolynomial.X i) (fun _=>zero_smul K _)]
  simp only [MvPolynomial.eval₂_sum,MvPolynomial.smul_eq_C_mul,
    MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.eval₂_X]
  apply Finset.sum_congr rfl
  intro e he
  simp only [quadraticEvaluationVector,Finsupp.coe_equivFunOnFinite_symm]
  rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _),map_prod]
  simp only [map_pow,mul_comm]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma characteristic_free_quadratic_product_proof {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i,0<d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i))
    (hNoInfinity : ∀ z : Fin (n+1) → K,z 0=0 →
      (∀ i,MvPolynomial.eval z (G i)=0) → z=0)
    (S : Finset (Fin n → K))
    (hS : (S:Set _)={x | ∀ i,MvPolynomial.eval (Fin.cons 1 x) (G i)=0}) :
    ∃ (mu : (Fin n → K) → ℕ) (c : K),c≠0 ∧ (∀ x∈S,0 < mu x) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A]
        (H : MvPolynomial (Fin (n+1)) A),H.IsHomogeneous 2 →
        homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases H (fun i=>MvPolynomial.map (algebraMap K A) (G i)))=
        algebraMap K A c * ∏ x∈S,
          (MvPolynomial.eval (fun j=>algebraMap K A ((Fin.cons (1:K) x : Fin (n+1) → K) j)) H)^mu x := by
  classical
  obtain ⟨mu,c,hc,hMu,hFactor⟩ :=
    characteristicFreeQuadraticResultant_factorization d hd G hG hNoInfinity S hS
  refine ⟨mu,c,hc,hMu,?_⟩
  intro A instA instKA H hH
  let psi : MvPolynomial (DegreeMonomial (n+1) 2) K →+* A :=
    MvPolynomial.eval₂Hom (algebraMap K A) (fun e=>H.coeff e.1)
  have hGeneric : MvPolynomial.map psi (genericQuadraticForm K n)=H := by
    unfold genericQuadraticForm
    simp only [map_sum,MvPolynomial.map_monomial,MvPolynomial.eval₂Hom_X',psi]
    exact (homogeneous_sum_monomials H hH).symm
  have hOriginal (i : Fin n) :
      MvPolynomial.map psi (MvPolynomial.map MvPolynomial.C (G i))=
        MvPolynomial.map (algebraMap K A) (G i) := by
    rw [MvPolynomial.map_map]
    have hComp : psi.comp MvPolynomial.C=algebraMap K A := by
      ext a
      simp [psi]
    rw [hComp]
  have hResultant : psi (characteristicFreeQuadraticResultant d G)=
      homogeneousResultant (Fin.lastCases 2 d)
        (Fin.lastCases H (fun i=>MvPolynomial.map (algebraMap K A) (G i))) := by
    unfold characteristicFreeQuadraticResultant
    rw [resultant_map_any_ring]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.lastCases_last] using hGeneric
    · simpa only [Fin.lastCases_castSucc] using hOriginal j
  have hSpecialized := congrArg psi hFactor
  rw [hResultant,map_mul,map_prod] at hSpecialized
  rw [hSpecialized]
  congr 1
  · exact MvPolynomial.eval₂Hom_C _ _ c
  · apply Finset.prod_congr rfl
    intro x hx
    rw [map_pow]
    congr 1
    exact quadratic_evaluation_linear_form_scalar_change x H hH
end APSCounting893.Main
end Component_13

open APSCounting893.Main
theorem solution {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i,0<d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i))
    (hNoInfinity : ∀ z : Fin (n+1) → K,z 0=0 →
      (∀ i,MvPolynomial.eval z (G i)=0) → z=0)
    (S : Finset (Fin n → K))
    (hS : (S:Set _)={x | ∀ i,MvPolynomial.eval (Fin.cons 1 x) (G i)=0}) :
    ∃ (mu : (Fin n → K) → ℕ) (c : K),c≠0 ∧ (∀ x∈S,0 < mu x) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A]
        (H : MvPolynomial (Fin (n+1)) A),H.IsHomogeneous 2 →
        homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases H (fun i=>MvPolynomial.map (algebraMap K A) (G i)))=
        algebraMap K A c * ∏ x∈S,
          (MvPolynomial.eval (fun j=>algebraMap K A ((Fin.cons (1:K) x : Fin (n+1) → K) j)) H)^mu x := by
  exact characteristic_free_quadratic_product_proof d hd G hG hNoInfinity S hS

