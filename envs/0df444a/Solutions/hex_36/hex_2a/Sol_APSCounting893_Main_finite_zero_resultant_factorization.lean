-- Prove2me | solution 1 for APSCounting893.Main.finite_zero_resultant_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:53:15.455595+00:00
-- url     : https://prove2.me/submissions/3515378e-501e-491a-8ce5-62d3e1bee655

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Theorems.hex_d1.hex_bb.Thm_APSCounting893_Main_algebraic_laurent_monomial_perturbation_finite
import Theorems.hex_aa.hex_b7.Thm_APSCounting893_Main_characteristic_free_resultant_root_criterion
import Theorems.hex_ec.hex_1b.Thm_APSCounting893_Main_normalized_perturbation_affine_residues
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_87.hex_fe.Thm_APSCounting893_Main_parameterized_resultant_infinity_filter
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_0

section Component_1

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
end Component_1

section Component_2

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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
open MvPolynomial
namespace APSCounting893.Main
lemma any_characteristic_eval_homogenize_infinity {R K : Type} [CommRing R] [Field K] {n : ℕ}
    (f : R →+* K) (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d)
    (x : Fin n → K) :
    MvPolynomial.eval₂ f (Fin.cons 0 x) (homogenizeAll d p) =
      MvPolynomial.eval₂ f x (homogeneousComponent d p) := by
  classical
  rw [homogenizeAll,MvPolynomial.eval₂_sum,homogeneousComponent_apply,MvPolynomial.eval₂_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_homogenize_monomial]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have hcount : e.sum (fun _ k => k) = e.degree := rfl
  rw [hcount]
  by_cases h : e.degree = d
  · simp only [h,Nat.sub_self,pow_zero,mul_one,ite_true,MvPolynomial.eval₂_monomial]
  · have hle := (MvPolynomial.le_totalDegree he).trans hd
    change e.degree ≤ d at hle
    have hlt : e.degree < d := lt_of_le_of_ne hle h
    simp only [if_neg h,zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)),mul_zero,zero_mul]


end APSCounting893.Main
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma homogeneous_resultant_pure_powers_any_ring {K : Type} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0<d i) :
    homogeneousResultant d (fun i=>(MvPolynomial.X i : MvPolynomial (Fin (n+1)) K)^d i)=1 := by
  classical
  let delta : ResultantVNP.CoeffVar d → ℤ := fun v=>if v.2.1=Finsupp.single v.1 (d v.1) then 1 else 0
  have hCoeff (v : ResultantVNP.CoeffVar d) :
      ((MvPolynomial.X v.1 : MvPolynomial (Fin (n+1)) K)^d v.1).coeff v.2.1=
        Int.castRingHom K (delta v) := by
    simp [MvPolynomial.coeff_X_pow,delta,eq_comm]
  unfold homogeneousResultant
  simp_rw [hCoeff]
  have hComp := MvPolynomial.eval₂_comp_left (Int.castRingHom K) (RingHom.id ℤ) delta (universalResultant d)
  simp only [RingHom.comp_id,MvPolynomial.eval₂_id] at hComp
  have hValue : MvPolynomial.eval₂ (Int.castRingHom K)
      (fun v=>Int.castRingHom K (delta v)) (universalResultant d)=
      Int.castRingHom K (MvPolynomial.eval delta (universalResultant d)) := by
    simpa only [Function.comp_def] using hComp.symm
  rw [hValue]
  have hNormalize := (Classical.epsilon_spec (normalized_resultant_foundation d hd).1).2.1
  change MvPolynomial.eval delta (universalResultant d)=1 at hNormalize
  rw [hNormalize,map_one]
end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
namespace APSCounting893.Main

lemma polynomial_zero_of_eval_zero_off_zero {K : Type*} [Field K] [Infinite K]
    (p : Polynomial K) (hp : ∀ s : K, s ≠ 0 → p.eval s = 0) : p = 0 := by
  have hh : Polynomial.X * p = 0 := Polynomial.zero_of_eval_zero _ (by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · simp [hp s hs])
  exact (mul_eq_zero.mp hh).resolve_left Polynomial.X_ne_zero

end APSCounting893.Main
end Component_7

section Component_8

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma any_characteristic_map_polynomial_constant_specialization {K : Type} [CommRing K] {σ : Type}
    (s : K) (p : MvPolynomial σ K) :
    MvPolynomial.map (Polynomial.evalRingHom s) (MvPolynomial.map Polynomial.C p) = p := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
  exact Polynomial.eval_C

lemma any_characteristic_resultant_monomial_perturbation_ne_zero {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K) (hG : ∀ i, (G i).IsHomogeneous (d i)) :
    homogeneousResultant d (fun i => MvPolynomial.map Polynomial.C (G i) +
      MvPolynomial.C Polynomial.X * MvPolynomial.X i ^ d i) ≠ (0 : Polynomial K) := by
  classical
  let A : Fin (n+1) → MvPolynomial (Fin (n+1)) (Polynomial K) := fun i =>
    MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (G i) + MvPolynomial.X i ^ d i
  let P : Polynomial K := homogeneousResultant d A
  have hP0 : P.eval 0 = 1 := by
    change (Polynomial.evalRingHom 0) (homogeneousResultant d A) = 1
    rw [resultant_map_any_ring]
    have hA : (fun i => MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (A i)) =
        (fun i => MvPolynomial.X i ^ d i) := by
      funext i
      simp [A,any_characteristic_map_polynomial_constant_specialization]
    rw [hA,homogeneous_resultant_pure_powers_any_ring d hd]
  obtain ⟨s,hs,hPs⟩ : ∃ s : K, s ≠ 0 ∧ P.eval s ≠ 0 := by
    by_contra h
    push Not at h
    have hz := polynomial_zero_of_eval_zero_off_zero P h
    rw [hz,Polynomial.eval_zero] at hP0
    exact zero_ne_one hP0
  have hPspec : P.eval s = homogeneousResultant d (fun i => MvPolynomial.C s * G i + MvPolynomial.X i ^ d i) := by
    change (Polynomial.evalRingHom s) (homogeneousResultant d A) = _
    rw [resultant_map_any_ring]
    apply congrArg (homogeneousResultant d)
    funext i
    simp [A,any_characteristic_map_polynomial_constant_specialization]
  intro hzero
  have hres : homogeneousResultant d (fun i => G i + MvPolynomial.C s⁻¹ * MvPolynomial.X i ^ d i) = 0 := by
    have he := congrArg (Polynomial.evalRingHom s⁻¹) hzero
    rw [map_zero,resultant_map_any_ring] at he
    have hB : (fun i : Fin (n+1) => MvPolynomial.map (Polynomial.evalRingHom s⁻¹)
        (MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.X i ^ d i)) =
        (fun i => G i + MvPolynomial.C s⁻¹ * MvPolynomial.X i ^ d i) := by
      funext i
      simp [any_characteristic_map_polynomial_constant_specialization]
    rw [hB] at he
    exact he
  have hhom (i : Fin (n+1)) : (G i + MvPolynomial.C s⁻¹ * MvPolynomial.X i ^ d i).IsHomogeneous (d i) := by
    apply (hG i).add
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (n+1)) s⁻¹).mul
      (MvPolynomial.isHomogeneous_X_pow i (d i))
  obtain ⟨x,hx,hroots⟩ := (homogeneous_resultant_zero_iff_any_characteristic d hd _ hhom).mp hres
  have hsroots (i : Fin (n+1)) : MvPolynomial.eval x (MvPolynomial.C s * G i + MvPolynomial.X i ^ d i) = 0 := by
    have hh := congrArg (fun z : K => s*z) (hroots i)
    simp only [map_add,map_mul,MvPolynomial.eval_C,map_pow,MvPolynomial.eval_X,mul_zero,mul_add] at hh ⊢
    simpa only [← mul_assoc,mul_inv_cancel₀ hs,one_mul] using hh
  have hhom' (i : Fin (n+1)) : (MvPolynomial.C s * G i + MvPolynomial.X i ^ d i).IsHomogeneous (d i) := by
    apply MvPolynomial.IsHomogeneous.add _ (MvPolynomial.isHomogeneous_X_pow _ _)
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (n+1)) s).mul (hG i)
  apply hPs
  rw [hPspec]
  exact (homogeneous_resultant_zero_iff_any_characteristic d hd _ hhom').mpr ⟨x,hx,hsroots⟩

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_9

section Component_10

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
end Component_10

section Component_11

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
end Component_11

section Component_12

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

abbrev BoundedDegreeMonomial (n D : ℕ) := {e : Fin n →₀ ℕ // e.degree ≤ D}

instance boundedDegreeMonomial_finite (n D : ℕ) : Finite (BoundedDegreeMonomial n D) := by
  apply Finite.of_injective (fun e : BoundedDegreeMonomial n D => fun i : Fin n =>
    (⟨e.1 i,Nat.lt_succ_of_le ((Finsupp.le_degree i e.1).trans e.2)⟩ : Fin (D+1)))
  intro a b h
  exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun h i)))

lemma finite_algebra_of_degree_lowering_relations {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (ξ : MvPolynomial (Fin n) K →ₐ[K] A) (hξ : Function.Surjective ξ)
    (N : Fin n → ℕ) (hN : ∀ i, 0 < N i)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, (p i).totalDegree < N i)
    (hrel : ∀ i, ξ (MvPolynomial.X i) ^ N i = ξ (p i)) : Module.Finite K A := by
  classical
  let D := ∑ i, (N i - 1)
  let S : Set A := Set.range (fun e : BoundedDegreeMonomial n D => ξ (MvPolynomial.monomial e.1 1))
  let V := Submodule.span K S
  have hmono : ∀ d : ℕ, ∀ e : Fin n →₀ ℕ, e.degree = d → ξ (MvPolynomial.monomial e 1) ∈ V := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro e he
      by_cases heD : e.degree ≤ D
      · exact Submodule.subset_span ⟨⟨e,heD⟩,rfl⟩
      have hi : ∃ i, N i ≤ e i := by
        by_contra hh
        push Not at hh
        have hh' : e.degree ≤ D := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum (fun i _ => by have := hh i; omega)
        exact heD hh'
      obtain ⟨i,hi⟩ := hi
      let b := e - Finsupp.single i (N i)
      have hle : Finsupp.single i (N i) ≤ e := Finsupp.single_le_iff.mpr hi
      have hbe : b + Finsupp.single i (N i) = e := tsub_add_cancel_of_le hle
      have hdegree : b.degree + N i = e.degree := by
        have hh := congrArg Finsupp.degree hbe
        simpa only [map_add,Finsupp.degree_single] using hh
      have hprod : ξ (MvPolynomial.monomial e 1) = ξ (MvPolynomial.monomial b 1 * p i) := by
        have hh : MvPolynomial.monomial e (1 : K) = MvPolynomial.monomial b 1 * MvPolynomial.X i ^ N i := by
          rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,hbe,one_mul]
        rw [hh,map_mul,map_pow,hrel,map_mul]
      rw [hprod]
      rw [(p i).as_sum,Finset.mul_sum,map_sum]
      apply Submodule.sum_mem
      intro a ha
      rw [MvPolynomial.monomial_mul,one_mul]
      have hm : ξ (MvPolynomial.monomial (b+a) ((p i).coeff a)) =
          (p i).coeff a • ξ (MvPolynomial.monomial (b+a) 1) := by
        simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
          map_smul ξ ((p i).coeff a) (MvPolynomial.monomial (b+a) 1)
      rw [hm]
      apply Submodule.smul_mem
      apply ih (b+a).degree _ (b+a) rfl
      have hh := MvPolynomial.le_totalDegree ha
      change a.degree ≤ (p i).totalDegree at hh
      have hh' := hp i
      rw [map_add]
      omega
  have hV : V = ⊤ := by
    apply top_unique
    intro a ha
    obtain ⟨q,rfl⟩ := hξ a
    rw [q.as_sum,map_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : ξ (MvPolynomial.monomial e (q.coeff e)) = q.coeff e • ξ (MvPolynomial.monomial e 1) := by
      simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
        map_smul ξ (q.coeff e) (MvPolynomial.monomial e 1)
    rw [hh]
    exact V.smul_mem _ (hmono e.degree e rfl)
  have hfg : V.FG := Submodule.fg_span (Set.finite_range _)
  exact Module.Finite.of_fg_top (hV ▸ hfg)

end APSCounting893.Main
end Component_12

section Component_13

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
namespace APSCounting893.Main

lemma totalDegree_lt_of_top_component_zero {K : Type} [CommRing K] {n D : ℕ}
    (p : MvPolynomial (Fin n) K) (hD : 0 < D) (hp : p.totalDegree ≤ D)
    (hz : homogeneousComponent D p = 0) : p.totalDegree < D := by
  classical
  have hb : p.totalDegree ≤ D-1 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro e he
    have hle := MvPolynomial.le_totalDegree he
    change e.degree ≤ p.totalDegree at hle
    have hne : e.degree ≠ D := by
      intro h
      have hh := congrArg (MvPolynomial.coeff e) hz
      rw [MvPolynomial.coeff_homogeneousComponent,if_pos h,MvPolynomial.coeff_zero] at hh
      exact (MvPolynomial.mem_support_iff.mp he) hh
    change e.degree ≤ D-1
    omega
  omega

lemma homogeneousComponent_mul_left {K : Type} [CommRing K] {n : ℕ}
    (p f : MvPolynomial (Fin n) K) {d D : ℕ} (hp : p.IsHomogeneous (D-d)) (hd : d ≤ D) :
    homogeneousComponent D (p*f) = p * homogeneousComponent d f := by
  rw [mul_comm,homogeneousComponent_mul_homogeneous f p hp (Nat.sub_le _ _),
    Nat.sub_sub_self hd,mul_comm]

end APSCounting893.Main
end Component_13

section Component_14

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma finite_quotient_of_no_top_form_roots {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) (d : Fin m → ℕ)
    (hdeg : ∀ j, (f j).totalDegree ≤ d j)
    (hroot : ∀ x : Fin n → K, (∀ j, MvPolynomial.eval x (homogeneousComponent (d j) (f j)) = 0) → x = 0) :
    Module.Finite K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range f)) := by
  classical
  let H : Fin m → MvPolynomial (Fin n) K := fun j => homogeneousComponent (d j) (f j)
  let J := Ideal.span (Set.range H)
  choose N0 hN0 using coordinate_power_mem_of_no_projective_root H hroot
  let N : Fin n → ℕ := fun i => N0 i + ∑ j, d j
  have hN (i : Fin n) : 0 < N i := (hN0 i).1.trans_le (Nat.le_add_right _ _)
  have hdN (i : Fin n) (j : Fin m) : d j ≤ N i := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => Nat.zero_le (d k)) (Finset.mem_univ j)
    dsimp [N]
    omega
  have hpow (i : Fin n) : MvPolynomial.X i ^ N i ∈ J := by
    dsimp only [N]
    rw [pow_add]
    exact J.mul_mem_right _ (hN0 i).2
  choose u hu using (fun i => Ideal.mem_span_range_iff_exists_fun.mp (hpow i))
  let g (i : Fin n) (j : Fin m) := homogeneousComponent (N i - d j) (u i j)
  have hgH (i : Fin n) : ∑ j, g i j * H j = MvPolynomial.X i ^ N i := by
    have hh := congrArg (homogeneousComponent (N i)) (hu i)
    rw [map_sum,homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow _ _)] at hh
    have hH (j : Fin m) : (H j).IsHomogeneous (d j) := homogeneousComponent_isHomogeneous _ _
    simp_rw [homogeneousComponent_mul_homogeneous _ _ (hH _) (hdN i _)] at hh
    exact hh
  let p (i : Fin n) : MvPolynomial (Fin n) K := MvPolynomial.X i ^ N i - ∑ j, g i j * f j
  have hpdeg (i : Fin n) : (p i).totalDegree ≤ N i := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact le_of_eq (MvPolynomial.totalDegree_X_pow _ _)
    · apply (MvPolynomial.totalDegree_finsetSum _ _).trans
      apply Finset.sup_le
      intro j hj
      have hgdeg : (g i j).totalDegree ≤ N i - d j :=
        (homogeneousComponent_isHomogeneous (N i - d j) (u i j)).totalDegree_le
      have hmul := MvPolynomial.totalDegree_mul (g i j) (f j)
      have hfdeg := hdeg j
      have hdji := hdN i j
      omega
  have hptop (i : Fin n) : homogeneousComponent (N i) (p i) = 0 := by
    dsimp only [p]
    rw [map_sub,map_sum,homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow _ _)]
    have hg (j : Fin m) : (g i j).IsHomogeneous (N i - d j) := homogeneousComponent_isHomogeneous _ _
    simp_rw [homogeneousComponent_mul_left _ _ (hg _) (hdN i _)]
    exact sub_eq_zero.mpr (hgH i).symm
  let I := Ideal.span (Set.range f)
  let ξ := Ideal.Quotient.mkₐ K I
  have hξf (j : Fin m) : ξ (f j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
  have hrel (i : Fin n) : ξ (MvPolynomial.X i) ^ N i = ξ (p i) := by
    simp only [p,map_sub,map_sum,map_mul,hξf,mul_zero,Finset.sum_const_zero,sub_zero,map_pow]
  exact finite_algebra_of_degree_lowering_relations ξ (Ideal.Quotient.mkₐ_surjective K I) N hN p
    (fun i => totalDegree_lt_of_top_component_zero (p i) (hN i) (hpdeg i) (hptop i)) hrel

end APSCounting893.Main
end Component_14

section Component_15

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma finite_zeroLocus_of_module_finite_quotient {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [Module.Finite K (MvPolynomial (Fin n) K ⧸ I)] :
    (MvPolynomial.zeroLocus K I).Finite := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I
  let ξ := Ideal.Quotient.mkₐ K I
  let point : (A →ₐ[K] K) → (Fin n → K) := fun ρ i => ρ (ξ (MvPolynomial.X i))
  apply (Set.finite_range point).subset
  intro x hx
  let ρ : A →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) hx
  refine ⟨ρ,?_⟩
  funext i
  change MvPolynomial.aeval (R := K) x (MvPolynomial.X i) = x i
  exact MvPolynomial.aeval_X x i

lemma finite_zeroLocus_of_no_top_form_roots {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) (d : Fin m → ℕ)
    (hdeg : ∀ j, (f j).totalDegree ≤ d j)
    (hroot : ∀ x : Fin n → K, (∀ j, MvPolynomial.eval x (homogeneousComponent (d j) (f j)) = 0) → x = 0) :
    {x : Fin n → K | ∀ j, MvPolynomial.eval x (f j) = 0}.Finite := by
  letI := finite_quotient_of_no_top_form_roots f d hdeg hroot
  have hh := finite_zeroLocus_of_module_finite_quotient (Ideal.span (Set.range f))
  simpa only [MvPolynomial.zeroLocus_span,Set.forall_mem_range,MvPolynomial.aeval_eq_eval] using hh

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma algebraic_laurent_homogeneous_perturbation_no_root {K : Type} [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) {n : ℕ} (d : Fin (n+1) → ℕ)
    (hd : ∀ i,0<d i) (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i)) :
    ∀ x : Fin (n+1) → AlgebraicLaurentField K,
      (∀ i,MvPolynomial.eval x
        (MvPolynomial.map (LaurentValuationData.constantEmbedding K) (G i)+
          MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i)=0) → x=0 := by
  let E := AlgebraicLaurentField K
  let phi : Polynomial K →+* E := D.ring.subtype.comp D.polynomialMap
  have hPhiInj : Function.Injective phi := Subtype.val_injective.comp D.polynomial_map_injective
  have hPhiC (c:K) : phi (Polynomial.C c)=LaurentValuationData.constantEmbedding K c := by
    change (D.polynomialMap (Polynomial.C c)).val=_
    simp only [LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      LaurentValuationData.coefficient_val]
  have hPhiX : phi Polynomial.X=D.parameter.val := by
    change (D.polynomialMap Polynomial.X).val=_
    simp only [LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  let F : Fin (n+1) → MvPolynomial (Fin (n+1)) E := fun i=>
    MvPolynomial.map (LaurentValuationData.constantEmbedding K) (G i)+
      MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i
  have hF (i:Fin (n+1)) : (F i).IsHomogeneous (d i) := by
    apply ((hG i).map _).add
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+1)) D.parameter.val).mul
        (MvPolynomial.isHomogeneous_X_pow i (d i))
  have hResultant : homogeneousResultant d F≠0 := by
    have hNonzero := any_characteristic_resultant_monomial_perturbation_ne_zero d hd G hG
    have hMap : phi (homogeneousResultant d (fun i=>MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.X i^d i))=homogeneousResultant d F := by
      rw [resultant_map_any_ring]
      congr 1
      funext i
      simp only [map_add,map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X,hPhiX,F]
      congr 1
      rw [MvPolynomial.map_map]
      have hComp : phi.comp Polynomial.C=LaurentValuationData.constantEmbedding K := by
        ext c
        exact hPhiC c
      rw [hComp]
    intro hz
    apply hNonzero
    apply hPhiInj
    rw [hMap,hz,map_zero]
  intro x hx
  by_contra hX
  exact hResultant ((homogeneous_resultant_zero_iff_any_characteristic d hd F hF).mpr ⟨x,hX,hx⟩)
lemma algebraic_laurent_monomial_perturbation_finite_proof (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (n : ℕ) (d : Fin (n+1) → ℕ)
    (hd : ∀ i,0<d i) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hDegree : ∀ i,(f i).totalDegree≤d i) :
    {x : Fin (n+1) → AlgebraicLaurentField K | ∀ i,MvPolynomial.eval x
      (MvPolynomial.map (LaurentValuationData.constantEmbedding K) (f i)+
        MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i)=0}.Finite := by
  let E := AlgebraicLaurentField K
  let F : Fin (n+1) → MvPolynomial (Fin (n+1)) E := fun i=>
    MvPolynomial.map (LaurentValuationData.constantEmbedding K) (f i)+
      MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i
  have hBound (i:Fin (n+1)) : (F i).totalDegree≤d i := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro e he
      exact (MvPolynomial.le_totalDegree
        (MvPolynomial.support_map_subset (LaurentValuationData.constantEmbedding K) (f i) he)).trans (hDegree i)
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simp only [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X_pow,zero_add,le_refl]
  have hTop (i:Fin (n+1)) : MvPolynomial.homogeneousComponent (d i) (F i)=
      MvPolynomial.map (LaurentValuationData.constantEmbedding K)
        (MvPolynomial.homogeneousComponent (d i) (f i))+
      MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i := by
    apply MvPolynomial.ext
    intro e
    simp only [F,MvPolynomial.coeff_homogeneousComponent,MvPolynomial.coeff_add,
      MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_pow]
    by_cases h:e.degree=d i
    · simp [h]
    · have hNot : e≠Finsupp.single i (d i) := by
        intro he
        exact h (by simp [he])
      simp [h,hNot,Ne.symm hNot]
  apply finite_zeroLocus_of_no_top_form_roots F d hBound
  intro x hx
  apply algebraic_laurent_homogeneous_perturbation_no_root D d hd
    (fun i=>MvPolynomial.homogeneousComponent (d i) (f i))
    (fun i=>MvPolynomial.homogeneousComponent_isHomogeneous _ _) x
  intro i
  rw [←hTop]
  exact hx i
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def homogenizedMonomialPerturbation {K : Type} [CommRing K] {N : ℕ}
    (f : Fin N → MvPolynomial (Fin N) K) (d : Fin N → ℕ) (i : Fin N) :
    MvPolynomial (Fin (N+1)) (Polynomial K) :=
  homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
    C Polynomial.X * X i.succ ^ d i

lemma mapped_polynomial_degree_bound {R S σ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

lemma homogenized_monomial_perturbation_homogeneous {K : Type} [Field K] {N : ℕ}
    (f : Fin N → MvPolynomial (Fin N) K) (d : Fin N → ℕ)
    (hDegree : ∀ i, (f i).totalDegree ≤ d i) (i : Fin N) :
    (homogenizedMonomialPerturbation f d i).IsHomogeneous (d i) := by
  apply IsHomogeneous.add
  · exact homogenizeAll_homogeneous _ _ ((mapped_polynomial_degree_bound Polynomial.C (f i)).trans (hDegree i))
  · simpa only [zero_add] using
      (isHomogeneous_C (Fin (N+1)) (Polynomial.X : Polynomial K)).mul
        (isHomogeneous_X_pow i.succ (d i))

lemma homogenized_monomial_perturbation_map {K E : Type} [CommRing K] [CommRing E] {N : ℕ}
    (φ : K →+* E) (t : E) (f : Fin N → MvPolynomial (Fin N) K) (d : Fin N → ℕ) (i : Fin N) :
    MvPolynomial.map (Polynomial.eval₂RingHom φ t) (homogenizedMonomialPerturbation f d i) =
      MvPolynomial.map φ (homogenizeAll (d i) (f i)) + C t * X i.succ ^ d i := by
  unfold homogenizedMonomialPerturbation
  rw [map_add, homogenizeAll_coefficient_map, MvPolynomial.map_map]
  have hComp : (Polynomial.eval₂RingHom φ t).comp Polynomial.C = φ := by
    apply RingHom.ext
    intro c
    exact Polynomial.eval₂_C _ _
  rw [hComp, ← homogenizeAll_coefficient_map]
  simp only [map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_X,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma homogenized_monomial_perturbation_chart {K : Type} [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) {N : ℕ}
    (f : Fin N → MvPolynomial (Fin N) K) (d : Fin N → ℕ)
    (hDegree : ∀ i, (f i).totalDegree ≤ d i)
    (x : Fin N → AlgebraicLaurentField K) (i : Fin N) :
    eval (Fin.cons 1 x)
      (MvPolynomial.map (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K) D.parameter.val)
        (homogenizedMonomialPerturbation f d i)) =
      eval₂ (LaurentValuationData.constantEmbedding K) x (f i) + D.parameter.val * x i ^ d i := by
  rw [homogenized_monomial_perturbation_map]
  simp only [map_add, map_mul, eval_C, map_pow, eval_X, Fin.cons_succ, eval_map]
  have h := eval_homogenize_scaled (LaurentValuationData.constantEmbedding K) (f i) (d i) (hDegree i) 1 x
  have hPoint : (Fin.cases (1 : AlgebraicLaurentField K) (fun j => 1 * x j) :
      Fin (N+1) → AlgebraicLaurentField K) = Fin.cons 1 x := by
    funext j
    exact Fin.cases rfl (fun k => by simp) j
  rw [hPoint, one_pow, one_mul] at h
  rw [h]

lemma homogenized_monomial_perturbation_no_infinity {K : Type} [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (n : ℕ)
    (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K) (d : Fin (n+1) → ℕ)
    (hd : ∀ i, 0 < d i) (hDegree : ∀ i, (f i).totalDegree ≤ d i) :
    ∀ z : Fin (n+1+1) → AlgebraicLaurentField K, z 0 = 0 →
      (∀ i, eval z (MvPolynomial.map
        (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K) D.parameter.val)
        (homogenizedMonomialPerturbation f d i)) = 0) → z = 0 := by
  intro z hz0 hz
  let y : Fin (n+1) → AlgebraicLaurentField K := fun j => z j.succ
  have hPoint : Fin.cons 0 y = z := by
    funext j
    exact Fin.cases hz0.symm (fun k => rfl) j
  have hy : y = 0 := by
    apply algebraic_laurent_homogeneous_perturbation_no_root D d hd
      (fun i => homogeneousComponent (d i) (f i))
      (fun i => homogeneousComponent_isHomogeneous _ _) y
    intro i
    have hh := hz i
    rw [homogenized_monomial_perturbation_map, ← hPoint] at hh
    simp only [map_add, map_mul, eval_C, map_pow, eval_X, Fin.cons_succ, eval_map] at hh ⊢
    rw [any_characteristic_eval_homogenize_infinity
      (LaurentValuationData.constantEmbedding K) (f i) (d i) (hDegree i)] at hh
    exact hh
  funext j
  exact Fin.cases hz0 (fun k => congrFun hy k) j
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma homogenized_perturbation_generic_fiber
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K) (d : Fin (n+1) → ℕ)
    (hd : ∀ i, 0 < d i) (hDegree : ∀ i, (f i).totalDegree ≤ d i) :
    ∃ S : Finset (Fin (n+1) → AlgebraicLaurentField K),
      ((S : Set _) = {x | ∀ i, eval₂ (LaurentValuationData.constantEmbedding K) x (f i) +
        D.parameter.val * x i ^ d i = 0}) ∧
      ((S : Set _) = {x | ∀ i, eval (Fin.cons 1 x)
        (MvPolynomial.map (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K) D.parameter.val)
          (homogenizedMonomialPerturbation f d i)) = 0}) ∧
      (∀ z : Fin (n+1+1) → AlgebraicLaurentField K, z 0 = 0 →
        (∀ i, eval z (MvPolynomial.map
          (Polynomial.eval₂RingHom (LaurentValuationData.constantEmbedding K) D.parameter.val)
          (homogenizedMonomialPerturbation f d i)) = 0) → z = 0) := by
  classical
  have hFinite := algebraic_laurent_monomial_perturbation_finite K D n d hd f hDegree
  let S := hFinite.toFinset
  have hS : (S : Set _) = {x | ∀ i, eval₂ (LaurentValuationData.constantEmbedding K) x (f i) +
      D.parameter.val * x i ^ d i = 0} := by
    ext x
    change x ∈ hFinite.toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    simp only [Set.mem_setOf_eq, map_add, map_mul, eval_map, eval_C, map_pow, eval_X]
  refine ⟨S, hS, ?_, homogenized_monomial_perturbation_no_infinity D n f d hd hDegree⟩
  rw [hS]
  ext x
  simp only [Set.mem_setOf_eq, homogenized_monomial_perturbation_chart D f d hDegree]
end APSCounting893.Main
end Component_18

section Component_19

set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) (k : ℕ) :
    coefficientIn v k (0 : MvPolynomial (Fin n) K) = 0 := by
  simp [coefficientIn]

lemma coefficientIn_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (e : Fin n →₀ ℕ) (a : K) :
    coefficientIn v k (monomial e a) =
      if e v = k then monomial (e - Finsupp.single v k) a else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficientIn_zero]
  · simp [coefficientIn, support_monomial, ha]

lemma coefficientIn_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p + q) = coefficientIn v k p + coefficientIn v k q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) =
    Finsupp.sum (AddMonoidAlgebra.coeff p)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) +
    Finsupp.sum (AddMonoidAlgebra.coeff q)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0)
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; split_ifs <;> simp
  · intro e a b; split_ifs <;> simp

lemma coefficientIn_sum {K : Type} [CommRing K] {n : ℕ} {ι : Type}
    (v : Fin n) (k : ℕ) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    coefficientIn v k (∑ i ∈ s, p i) = ∑ i ∈ s, coefficientIn v k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientIn_zero]
  | @insert i s hi ih => simp [hi, coefficientIn_add, ih]

lemma coefficientIn_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (coefficientIn v k p).coeff e =
      if e v = 0 then p.coeff (e + Finsupp.single v k) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientIn_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial d a =>
    rw [coefficientIn_monomial]
    by_cases hd : d v = k
    · rw [if_pos hd]
      by_cases he : e v = 0
      · rw [if_pos he, coeff_monomial, coeff_monomial]
        have hle : Finsupp.single v k ≤ d := Finsupp.single_le_iff.mpr hd.ge
        have hi : d - Finsupp.single v k = e ↔ d = e + Finsupp.single v k := by
          constructor
          · intro h; rw [← h, tsub_add_cancel_of_le hle]
          · intro h; simp [h]
        simp only [hi]
      · rw [if_neg he, coeff_monomial]
        have hi : d - Finsupp.single v k ≠ e := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f v) h
          simp [Finsupp.tsub_apply, hd] at this
          exact he this.symm
        simp [hi]
    · rw [if_neg hd, coeff_zero]
      split_ifs with he
      · rw [coeff_monomial]
        have hi : d ≠ e + Finsupp.single v k := by
          intro h; apply hd
          simpa [he] using congrArg (fun f : Fin n →₀ ℕ => f v) h
        simp [hi]
      · rfl

lemma coefficientIn_ne_zero_iff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k p ≠ 0 ↔ ∃ e ∈ p.support, e v = k := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    rw [coefficientIn_coeff] at he
    split_ifs at he with hv
    · refine ⟨e + Finsupp.single v k, mem_support_iff.mpr he, ?_⟩
      simp [hv]
    · exact (he rfl).elim
  · rintro ⟨e, he, hv⟩ h
    have ha : (e - Finsupp.single v k) v = 0 := by simp [Finsupp.tsub_apply, hv]
    have hb : e - Finsupp.single v k + Finsupp.single v k = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.ge)
    have := congrArg (coeff (e - Finsupp.single v k)) h
    simpa [coefficientIn_coeff, ha, hb, mem_support_iff.mp he] using this

lemma trailingCoefficient_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    trailingCoefficient v p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  rw [trailingCoefficient, dif_pos hs, coefficientIn_ne_zero_iff]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))

lemma coefficientIn_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    (coefficientIn v k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coefficientIn_coeff] at hc
  split_ifs at hc with hv
  · have hd := le_totalDegree (mem_support_iff.mpr hc)
    have hadd : (e + Finsupp.single v k).sum (fun _ a => a) =
        e.sum (fun _ a => a) + k := by
      simp [Finsupp.sum_add_index']
    rw [hadd] at hd
    exact (Nat.le_add_right _ _).trans hd
  · exact (hc rfl).elim

lemma trailingCoefficient_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    (trailingCoefficient v p).totalDegree ≤ p.totalDegree := by
  classical
  unfold trailingCoefficient
  split_ifs
  · exact coefficientIn_totalDegree_le ..
  · simp

lemma trailingCoefficient_eq_of_min {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ)
    (hk : coefficientIn v k p ≠ 0)
    (hmin : ∀ j < k, coefficientIn v j p = 0) :
    trailingCoefficient v p = coefficientIn v k p := by
  classical
  obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v k p).mp hk
  have hs : p.support.Nonempty := ⟨e, he⟩
  rw [trailingCoefficient, dif_pos hs]
  congr 1
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨e, he, hv⟩
  · by_contra h
    have hlt := Nat.lt_of_not_ge h
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e v)))
    have hz := hmin _ hlt
    exact ((coefficientIn_ne_zero_iff v _ p).mpr ⟨d, hd, heq⟩) hz

lemma coefficientIn_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (MvPolynomial.map f p) =
      MvPolynomial.map f (coefficientIn v k p) := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_map]
  split_ifs <;> simp

lemma trailingCoefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.map f (trailingCoefficient v p) ≠ 0) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h] at hp
  let k := (p.support.image (fun e => e v)).min' (hs.image _)
  have htc : trailingCoefficient v p = coefficientIn v k p := by
    simp [trailingCoefficient, hs, k]
  rw [htc] at hp ⊢
  rw [← coefficientIn_map] at hp ⊢
  apply trailingCoefficient_eq_of_min v _ k hp
  intro j hj
  rw [coefficientIn_map]
  have hz : coefficientIn v j p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v j p).mp h
    have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz]

lemma specializeParameters_monomial {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (e : Fin (s + (k + 1)) →₀ ℕ) (a : ℚ) :
    specializeParameters theta (monomial e a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)))
        (algebraMap ℚ K a * ∏ i : Fin s, theta i ^ e (i.castAdd (k + 1))) := by
  classical
  simp only [specializeParameters, eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod_pow]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [monomial_eq]
  simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp [map_mul, map_prod, map_pow, mul_assoc]

lemma specializeParameters_coefficientIn {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1)) (j : ℕ)
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) :
    specializeParameters theta (coefficientIn (v.natAdd s) j p) =
      coefficientIn v j (specializeParameters theta p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coefficientIn_add, specializeParameters, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial e a =>
    rw [coefficientIn_monomial, specializeParameters_monomial, coefficientIn_monomial]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with he
    · rw [specializeParameters_monomial]
      have haux : Finsupp.equivFunOnFinite.symm
          (fun i : Fin (k + 1) => (e - Finsupp.single (v.natAdd s) j) (i.natAdd s)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)) -
            Finsupp.single v j := by
        ext i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      rw [haux]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      have hn : i.castAdd (k + 1) ≠ v.natAdd s := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hn, Ne.symm hn]
    · simp [specializeParameters]

lemma totalDegree_eval₂_linear {K L : Type} [CommRing K] [CommRing L] {n m : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial (Fin m) L)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  simpa [Finsupp.sum_fintype] using (le_totalDegree he)

lemma specializeParameters_trailingCoefficient {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ)
    (hp : specializeParameters theta (trailingCoefficient (v.natAdd s) p) ≠ 0) :
    specializeParameters theta (trailingCoefficient (v.natAdd s) p) =
      trailingCoefficient v (specializeParameters theta p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h, specializeParameters] at hp
  let j := (p.support.image (fun e => e (v.natAdd s))).min' (hs.image _)
  have htc : trailingCoefficient (v.natAdd s) p = coefficientIn (v.natAdd s) j p := by
    simp [trailingCoefficient, hs, j]
  rw [htc, specializeParameters_coefficientIn] at hp ⊢
  symm
  apply trailingCoefficient_eq_of_min v _ j hp
  intro i hi
  rw [← specializeParameters_coefficientIn]
  have hz : coefficientIn (v.natAdd s) i p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff (v.natAdd s) i p).mp h
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz, specializeParameters]

lemma specialization_nonzero_witness {s k : ℕ}
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : MvPolynomial (Fin s) ℚ,
      A ≠ 0 ∧ A.totalDegree ≤ p.totalDegree ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        eval₂ (algebraMap ℚ K) theta A ≠ 0 → specializeParameters theta p ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (s + (k + 1)) → ℚ, eval x p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa using h x
  let z : Fin (k + 1) → ℚ := fun i => x (i.natAdd s)
  let freeze : MvPolynomial (Fin (s + (k + 1))) ℚ →+* MvPolynomial (Fin s) ℚ :=
    eval₂Hom C (Fin.addCases X (fun i => C (z i)))
  have commute (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K) :
      (eval₂Hom (algebraMap ℚ K) theta).comp freeze =
        (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i))).comp
          (eval₂Hom (C.comp (algebraMap ℚ K)) (Fin.addCases (fun i => C (theta i)) X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [freeze]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [freeze]
      · intro j; simp [freeze]
  refine ⟨freeze p, ?_, ?_, ?_⟩
  · intro h
    have hcomp : (eval₂Hom (RingHom.id ℚ) (fun i => x (i.castAdd (k + 1)))).comp freeze =
        eval₂Hom (RingHom.id ℚ) x := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [freeze]
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [freeze]
        · intro j; simp [freeze, z]
    apply hx
    change (eval₂Hom (RingHom.id ℚ) x) p = 0
    rw [← hcomp, RingHom.comp_apply, h, map_zero]
  · apply totalDegree_eval₂_linear (RingHom.id ℚ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  · intro K _ _ theta hA hz
    apply hA
    change (eval₂Hom (algebraMap ℚ K) theta) (freeze p) = 0
    rw [← RingHom.comp_apply, commute K theta, RingHom.comp_apply]
    change (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i)))
      (specializeParameters theta p) = 0
    rw [hz, map_zero]

lemma nestedTrailing_specialization_aux {s k : ℕ}
    (order : List (Fin (k + 1)))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : Fin order.length → MvPolynomial (Fin s) ℚ,
      (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ p.totalDegree) ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        (∀ i, eval₂ (algebraMap ℚ K) theta (A i) ≠ 0) →
        specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) p) =
          nestedTrailing order (specializeParameters theta p) := by
  classical
  induction order generalizing p with
  | nil =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro K _ _ theta h
      rfl
  | cons v order ih =>
    let q := trailingCoefficient (v.natAdd s) p
    have hq : q ≠ 0 := trailingCoefficient_ne_zero _ _ hp
    obtain ⟨a, ha, had, haw⟩ := specialization_nonzero_witness q hq
    obtain ⟨B, hB, hBw⟩ := ih q hq
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro ha (had.trans (trailingCoefficient_totalDegree_le _ _))
      · simpa using And.intro (hB j).1
          ((hB j).2.trans (trailingCoefficient_totalDegree_le _ _))
    · intro K _ _ theta hA
      have hqa : specializeParameters theta q ≠ 0 := haw K theta (by simpa using hA 0)
      have htc := specializeParameters_trailingCoefficient theta v p hqa
      have htail : ∀ i, eval₂ (algebraMap ℚ K) theta (B i) ≠ 0 := by
        intro i; simpa using hA i.succ
      have hrec := hBw K theta htail
      change specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) q) =
        nestedTrailing order (trailingCoefficient v (specializeParameters theta p))
      rw [← htc]
      exact hrec

end APSCounting893.Main
end Component_19

section Component_20

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def splitVariable {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) : Polynomial (MvPolynomial (Fin n) K) :=
  ∑ e ∈ p.support, Polynomial.monomial (e v) (MvPolynomial.monomial (e.erase v) (p.coeff e))

lemma splitVariable_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    splitVariable v (0 : MvPolynomial (Fin n) K) = 0 := by simp [splitVariable]

lemma splitVariable_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (e : Fin n →₀ ℕ) (a : K) :
    splitVariable v (monomial e a) = Polynomial.monomial (e v) (monomial (e.erase v) a) := by
  classical
  by_cases ha : a = 0
  · simp [ha, splitVariable_zero]
  · simp [splitVariable, support_monomial, ha]

lemma splitVariable_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    splitVariable v (p + q) = splitVariable v p + splitVariable v q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a)) =
      Finsupp.sum (AddMonoidAlgebra.coeff p) (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a)) +
      Finsupp.sum (AddMonoidAlgebra.coeff q) (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a))
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; simp
  · intro e a b; simp

lemma splitVariable_mul {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    splitVariable v (p * q) = splitVariable v p * splitVariable v q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp only [add_mul, splitVariable_add, hp, hr]
  | monomial e a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => simp only [mul_add, splitVariable_add, hq, hr]
    | monomial f b =>
      rw [monomial_mul, splitVariable_monomial, splitVariable_monomial, splitVariable_monomial,
        Polynomial.monomial_mul_monomial, monomial_mul]
      simp only [Finsupp.add_apply, Finsupp.erase_add]

lemma splitVariable_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ) :
    (splitVariable v p).coeff k = coefficientIn v k p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [splitVariable_add, Polynomial.coeff_add, hp, hq, coefficientIn_add]
  | monomial e a =>
    rw [splitVariable_monomial, Polynomial.coeff_monomial, coefficientIn_monomial]
    have he : e.erase v = e - Finsupp.single v (e v) := by
      ext i
      by_cases hi : i = v
      · subst i; simp
      · simp [hi]
    split_ifs with h
    · rw [h] at he
      rw [he]
    · rfl

lemma splitVariable_eval {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval (X v) (splitVariable v p) = p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [splitVariable_add, Polynomial.eval_add, hp, hq]
  | monomial e a =>
    rw [splitVariable_monomial, Polynomial.eval_monomial]
    rw [X_pow_eq_monomial, monomial_mul, mul_one]
    rw [Finsupp.erase_add_single]

lemma splitVariable_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) : splitVariable v p ≠ 0 := by
  intro h
  have hh := splitVariable_eval v p
  rw [h, Polynomial.eval_zero] at hh
  exact hp hh.symm

end APSCounting893.Main
end Component_20

section Component_21

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma trailingCoefficient_eq_split {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    trailingCoefficient v p = (splitVariable v p).trailingCoeff := by
  classical
  by_cases hp : p = 0
  · subst p
    simp [trailingCoefficient, splitVariable_zero]
  · have hsplit := splitVariable_ne_zero v p hp
    rw [Polynomial.trailingCoeff]
    rw [splitVariable_coeff]
    apply trailingCoefficient_eq_of_min
    · rw [← splitVariable_coeff]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hsplit
    · intro j hj
      rw [← splitVariable_coeff]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj

lemma trailingCoefficient_mul {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    trailingCoefficient v (p * q) = trailingCoefficient v p * trailingCoefficient v q := by
  rw [trailingCoefficient_eq_split, splitVariable_mul, Polynomial.trailingCoeff_mul,
    ← trailingCoefficient_eq_split, ← trailingCoefficient_eq_split]

lemma splitVariable_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : splitVariable v (C a) = Polynomial.C (C a) := by
  change splitVariable v (monomial 0 a) = _
  rw [splitVariable_monomial]
  simp

lemma trailingCoefficient_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : trailingCoefficient v (C a) = C a := by
  rw [trailingCoefficient_eq_split, splitVariable_C]
  simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_C]

noncomputable def trailingCoefficientHom {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) : MvPolynomial (Fin n) K →* MvPolynomial (Fin n) K where
  toFun := trailingCoefficient v
  map_one' := by simpa using trailingCoefficient_C v (1 : K)
  map_mul' := trailingCoefficient_mul v

lemma trailingCoefficient_pow {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    trailingCoefficient v (p ^ m) = trailingCoefficient v p ^ m :=
  (trailingCoefficientHom v).map_pow p m

lemma trailingCoefficient_prod {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    {ι : Type} (v : Fin n) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    trailingCoefficient v (∏ i ∈ s, p i) = ∏ i ∈ s, trailingCoefficient v (p i) :=
  map_prod (trailingCoefficientHom v) p s

end APSCounting893.Main
end Component_21

section Component_22

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero_mul {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v 0 (p * q) = coefficientIn v 0 p * coefficientIn v 0 q := by
  rw [← splitVariable_coeff, splitVariable_mul, Polynomial.mul_coeff_zero,
    splitVariable_coeff, splitVariable_coeff]

lemma coefficientIn_zero_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : coefficientIn v 0 (C a) = C a := by
  rw [← splitVariable_coeff, splitVariable_C, Polynomial.coeff_C_zero]

lemma coefficientIn_neg {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (-p) = -coefficientIn v k p := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_neg]
  split_ifs <;> simp

lemma coefficientIn_sub {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p - q) = coefficientIn v k p - coefficientIn v k q := by
  rw [sub_eq_add_neg, coefficientIn_add, coefficientIn_neg, sub_eq_add_neg]

lemma coefficientIn_zero_X {K : Type} [CommRing K] {n : ℕ}
    (v j : Fin n) : coefficientIn v 0 (X j : MvPolynomial (Fin n) K) =
      if j = v then 0 else X j := by
  classical
  change coefficientIn v 0 (monomial (Finsupp.single j 1) (1 : K)) = _
  rw [coefficientIn_monomial]
  by_cases hj : j = v
  · subst j; simp
  · simp [Finsupp.single_apply, hj, Ne.symm hj]
    rfl

lemma coefficientIn_zero_pow {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    coefficientIn v 0 (p ^ m) = coefficientIn v 0 p ^ m := by
  induction m with
  | zero => simpa using coefficientIn_zero_C v (1 : K)
  | succ m ih => rw [pow_succ, coefficientIn_zero_mul, ih, pow_succ]

lemma trailingCoefficient_eq_of_zero_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : coefficientIn v 0 p ≠ 0) :
    trailingCoefficient v p = coefficientIn v 0 p :=
  trailingCoefficient_eq_of_min v p 0 hp (fun j hj => False.elim (Nat.not_lt_zero j hj))

end APSCounting893.Main
end Component_22

section Component_23

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_HAtPoint_zero (F : RawMap) (lambda : Affine ℂ (F.n + 1))
    (z : Fin (F.n + (F.n + 1) + 1) → PuiseuxAmbient) :
    coefficientIn (0 : Fin 2) 0 (HAtPoint F lambda z) =
      X 1 * C (z 0 ^ 2) - C (z 0 * ∑ j : Fin (F.n + 1),
        HahnSeries.C (lambda j) * z (j.natAdd F.n).succ) := by
  classical
  simp [HAtPoint, coefficientIn_add, coefficientIn_sub, coefficientIn_sum,
    coefficientIn_zero_mul, coefficientIn_zero_C, coefficientIn_zero_X, coefficientIn_zero_pow]

lemma trailing_HAtPoint_affine (F : RawMap) (lambda : Affine ℂ (F.n + 1))
    (z : Fin (F.n + (F.n + 1) + 1) → PuiseuxAmbient) (hz : z 0 ≠ 0) :
    trailingCoefficient (0 : Fin 2) (HAtPoint F lambda z) =
      X 1 * C (z 0 ^ 2) - C (z 0 * ∑ j : Fin (F.n + 1),
        HahnSeries.C (lambda j) * z (j.natAdd F.n).succ) := by
  have hnonzero : coefficientIn (0 : Fin 2) 0 (HAtPoint F lambda z) ≠ 0 := by
    rw [coefficientIn_HAtPoint_zero]
    intro h
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) h
    rw [mul_comm (X 1) (C (z 0 ^ 2)), coeff_sub, coeff_C_mul] at hc
    have hm : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)
    simp only [coeff_X_same, mul_one, coeff_C, if_neg hm, sub_zero, coeff_zero] at hc
    exact pow_ne_zero 2 hz hc
  rw [trailingCoefficient_eq_of_zero_coeff _ _ hnonzero, coefficientIn_HAtPoint_zero]

lemma trailing_HAtPoint_chart_one (F : RawMap) (lambda : Affine ℂ (F.n + 1))
    (z : Fin (F.n + (F.n + 1) + 1) → PuiseuxAmbient) (hz : z 0 = 1) :
    trailingCoefficient (0 : Fin 2) (HAtPoint F lambda z) =
      X 1 - C (∑ j : Fin (F.n + 1), HahnSeries.C (lambda j) * z (j.natAdd F.n).succ) := by
  rw [trailing_HAtPoint_affine F lambda z (by rw [hz]; exact one_ne_zero), hz]
  simp

lemma trailingCoefficient_self_X {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (v : Fin n) : trailingCoefficient v (X v : MvPolynomial (Fin n) K) = 1 := by
  classical
  have hcoef : coefficientIn v 1 (X v : MvPolynomial (Fin n) K) = 1 := by
    change coefficientIn v 1 (monomial (Finsupp.single v 1) 1) = _
    rw [coefficientIn_monomial]
    simp
  have he := trailingCoefficient_eq_of_min v (X v : MvPolynomial (Fin n) K) 1
    (by rw [hcoef]; exact one_ne_zero) (fun j hj => by
      have hj0 : j = 0 := by omega
      subst j
      simp [coefficientIn_zero_X])
  exact he.trans hcoef

end APSCounting893.Main
end Component_23

section Component_24

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero_diagonal {K : Type} [CommRing K] {n N : ℕ}
    (v : Fin n) (z : Fin N → K) :
    coefficientIn v 0 (∑ j : Fin N, X v ^ (j.val + 1) * C (z j ^ 2)) = 0 := by
  classical
  simp [coefficientIn_sum, coefficientIn_zero_mul, coefficientIn_zero_pow,
    coefficientIn_zero_X, coefficientIn_zero_C]

lemma diagonal_form_cons {K : Type} [CommRing K] {n N : ℕ}
    (v : Fin n) (z : Fin (N + 1) → K) :
    (∑ j : Fin (N + 1), X v ^ (j.val + 1) * C (z j ^ 2)) =
      X v * (C (z 0 ^ 2) + ∑ j : Fin N, X v ^ (j.val + 1) * C (z j.succ ^ 2)) := by
  classical
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ]
  ring

lemma trailing_diagonal_constant {K : Type} [Field K] {n N : ℕ}
    (v : Fin n) (z : Fin N → K) (hz : z ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      trailingCoefficient v (∑ j : Fin N, X v ^ (j.val + 1) * C (z j ^ 2)) = C c := by
  classical
  induction N with
  | zero =>
    exact False.elim (hz (funext (fun j => Fin.elim0 j)))
  | succ N ih =>
    rw [diagonal_form_cons, trailingCoefficient_mul, trailingCoefficient_self_X, one_mul]
    by_cases hhead : z 0 = 0
    · have htail : (fun j : Fin N => z j.succ) ≠ 0 := by
        intro h
        apply hz
        funext j
        exact Fin.cases hhead (fun k => congrFun h k) j
      obtain ⟨c, hc, hct⟩ := ih (fun j => z j.succ) htail
      refine ⟨c, hc, ?_⟩
      simpa only [hhead, zero_pow (by decide : 2 ≠ 0), map_zero, zero_add] using hct
    · have hc : z 0 ^ 2 ≠ 0 := pow_ne_zero 2 hhead
      refine ⟨z 0 ^ 2, hc, ?_⟩
      have hcoef : coefficientIn v 0
          (C (z 0 ^ 2) + ∑ j : Fin N, X v ^ (j.val + 1) * C (z j.succ ^ 2)) = C (z 0 ^ 2) := by
        rw [coefficientIn_add, coefficientIn_zero_C, coefficientIn_zero_diagonal, add_zero]
      have hcoeff : coefficientIn v 0
          (C (z 0 ^ 2) + ∑ j : Fin N, X v ^ (j.val + 1) * C (z j.succ ^ 2)) ≠ 0 := by
        rw [hcoef]
        intro hzC
        have hh := congrArg (MvPolynomial.coeff (0 : Fin n →₀ ℕ)) hzC
        apply hc
        simpa only [coeff_C, if_pos rfl, ite_true, coeff_zero] using hh
      rw [trailingCoefficient_eq_of_zero_coeff _ _ hcoeff, hcoef]

lemma trailing_HAtPoint_infinity (F : RawMap) (lambda : Affine ℂ (F.n + 1))
    (z : Fin (F.n + (F.n + 1) + 1) → PuiseuxAmbient) (hz : z ≠ 0) (h0 : z 0 = 0) :
    ∃ c : PuiseuxAmbient, c ≠ 0 ∧ trailingCoefficient (0 : Fin 2) (HAtPoint F lambda z) = C c := by
  have htail : (fun j : Fin (F.n + (F.n + 1)) => z j.succ) ≠ 0 := by
    intro h
    apply hz
    funext j
    exact Fin.cases h0 (fun k => congrFun h k) j
  obtain ⟨c, hc, hct⟩ := trailing_diagonal_constant (0 : Fin 2) (fun j => z j.succ) htail
  refine ⟨c, hc, ?_⟩
  simpa only [HAtPoint, h0, zero_pow (by decide : 2 ≠ 0), map_zero, mul_zero, zero_mul,
    sub_zero, sub_self, zero_add] using hct

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def pointSeparatingPolynomial {K : Type} [CommRing K] {N : ℕ}
    (z : Fin (N+1) → K) (a : K) : MvPolynomial (Fin 2) K :=
  X 1*C (z 0^2)-C (z 0*a)+
    ∑ j : Fin N,X 0^(j.val+1)*C (z j.succ^2)
lemma point_separating_zero_coefficient {K : Type} [CommRing K] {N : ℕ}
    (z : Fin (N+1) → K) (a : K) :
    coefficientIn 0 0 (pointSeparatingPolynomial z a)=X 1*C (z 0^2)-C (z 0*a) := by
  classical
  simp [pointSeparatingPolynomial,coefficientIn_add,coefficientIn_sub,coefficientIn_sum,
    coefficientIn_zero_mul,coefficientIn_zero_C,coefficientIn_zero_X,coefficientIn_zero_pow]
lemma point_separating_trailing_affine {K : Type} [Field K] {N : ℕ}
    (z : Fin (N+1) → K) (a : K) (h:z 0≠0) :
    trailingCoefficient 0 (pointSeparatingPolynomial z a)=
      C (z 0^2)*(X 1-C (a/z 0)) := by
  have hNonzero : coefficientIn 0 0 (pointSeparatingPolynomial z a)≠0 := by
    rw [point_separating_zero_coefficient]
    intro hz
    have he:=congrArg (MvPolynomial.coeff (Finsupp.single (1:Fin 2) 1)) hz
    rw [mul_comm (X 1) (C (z 0^2)),coeff_sub,coeff_C_mul] at he
    have hM : (0:Fin 2 →₀ ℕ)≠Finsupp.single (1:Fin 2) 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)
    simp only [coeff_X_same,mul_one,coeff_C,if_neg hM,sub_zero,coeff_zero] at he
    exact pow_ne_zero 2 h he
  rw [trailingCoefficient_eq_of_zero_coeff _ _ hNonzero,point_separating_zero_coefficient]
  have hScale : z 0*a=z 0^2*(a/z 0) := by field_simp [h]
  rw [hScale,map_mul]
  ring
lemma point_separating_trailing_infinity {K : Type} [Field K] {N : ℕ}
    (z : Fin (N+1) → K) (a : K) (hz:z≠0) (h:z 0=0) :
    ∃ c : K,c≠0 ∧ trailingCoefficient 0 (pointSeparatingPolynomial z a)=C c := by
  have hTail : (fun j:Fin N=>z j.succ)≠0 := by
    intro hZero
    apply hz
    funext j
    exact Fin.cases h (fun k=>congrFun hZero k) j
  obtain ⟨c,hc,hTrailing⟩ := trailing_diagonal_constant (0:Fin 2) (fun j:Fin N=>z j.succ) hTail
  exact ⟨c,hc,by simpa [pointSeparatingPolynomial,h] using hTrailing⟩
open Classical in
lemma characteristic_free_infinity_filter_proof {K ι : Type} [Field K] (N : ℕ)
    (S : Finset ι) (z : ι → Fin (N+1) → K) (a : ι → K) (mu : ι → ℕ)
    (hZ : ∀ i∈S,z i≠0) :
    ∃ c : K,c≠0 ∧
      trailingCoefficient (0:Fin 2) (∏ i∈S,
        (X 1*C (z i 0^2)-C (z i 0*a i)+
          ∑ j:Fin N,X 0^(j.val+1)*C (z i j.succ^2))^mu i)=
      C c*∏ i∈S.filter (fun i=>z i 0≠0),(X 1-C (a i/z i 0))^mu i := by
  classical
  let lin : ι → MvPolynomial (Fin 2) K := fun i=>X 1-C (a i/z i 0)
  have hEach : ∀ i,∃ c : K,i∈S → c≠0 ∧
      trailingCoefficient 0 (pointSeparatingPolynomial (z i) (a i))=
        C c*(if z i 0≠0 then lin i else 1) := by
    intro i
    by_cases hi:i∈S
    · by_cases h0:z i 0=0
      · obtain ⟨c,hc,hTrailing⟩ := point_separating_trailing_infinity (z i) (a i) (hZ i hi) h0
        exact ⟨c,fun _=>⟨hc,by simpa only [h0,ne_eq,not_true_eq_false,ite_false,mul_one] using hTrailing⟩⟩
      · exact ⟨z i 0^2,fun _=>⟨pow_ne_zero 2 h0,by
          rw [if_pos h0]
          exact point_separating_trailing_affine (z i) (a i) h0⟩⟩
    · exact ⟨1,fun h=>False.elim (hi h)⟩
  choose scalar hScalar using hEach
  refine ⟨∏ i∈S,scalar i^mu i,
    Finset.prod_ne_zero_iff.mpr (fun i hi=>pow_ne_zero _ (hScalar i hi).1),?_⟩
  change trailingCoefficient 0 (∏ i∈S,pointSeparatingPolynomial (z i) (a i)^mu i)=_
  rw [trailingCoefficient_prod]
  simp only [trailingCoefficient_pow]
  calc
    ∏ i∈S,trailingCoefficient 0 (pointSeparatingPolynomial (z i) (a i))^mu i=
        ∏ i∈S,(C (scalar i)*(if z i 0≠0 then lin i else 1))^mu i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [(hScalar i hi).2]
    _=C (∏ i∈S,scalar i^mu i)*∏ i∈S.filter (fun i=>z i 0≠0),lin i^mu i := by
      simp only [mul_pow,←map_pow,Finset.prod_mul_distrib]
      rw [←map_prod]
      congr 1
      simp only [ite_pow,one_pow,Finset.prod_filter]
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma point_separating_polynomial_map {R S : Type} [CommRing R] [CommRing S]
    {N : ℕ} (f : R →+* S) (z : Fin (N+1) → R) (a : R) :
    MvPolynomial.map f (pointSeparatingPolynomial z a) =
      pointSeparatingPolynomial (fun j => f (z j)) (f a) := by
  classical
  simp only [pointSeparatingPolynomial, map_add, map_sub, map_mul, map_sum, map_pow,
    MvPolynomial.map_X, MvPolynomial.map_C]

lemma point_separating_polynomial_nonzero {K : Type} [Field K] {N : ℕ}
    (z : Fin (N+1) → K) (a : K) (hz : z ≠ 0) : pointSeparatingPolynomial z a ≠ 0 := by
  classical
  by_cases h0 : z 0 = 0
  · obtain ⟨c, hc, hTC⟩ := point_separating_trailing_infinity z a hz h0
    intro h
    rw [h] at hTC
    have hC : MvPolynomial.C c = (0 : MvPolynomial (Fin 2) K) := by
      simpa [trailingCoefficient] using hTC.symm
    exact hc ((MvPolynomial.C_injective (Fin 2) K) (hC.trans MvPolynomial.C.map_zero.symm))
  · have hNonzero : coefficientIn 0 0 (pointSeparatingPolynomial z a) ≠ 0 := by
      rw [point_separating_zero_coefficient]
      intro hz
      have he := congrArg (MvPolynomial.coeff (Finsupp.single (1 : Fin 2) 1)) hz
      rw [mul_comm (MvPolynomial.X 1) (MvPolynomial.C (z 0 ^ 2)),
        MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] at he
      have hM : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)
      simp only [MvPolynomial.coeff_X_same, mul_one, MvPolynomial.coeff_C,
        if_neg hM, sub_zero, MvPolynomial.coeff_zero] at he
      exact pow_ne_zero 2 h0 he
    intro h
    rw [h, coefficientIn_zero] at hNonzero
    exact hNonzero rfl

lemma algebraic_laurent_point_polynomial_residue_nonzero
    {K : Type} [Field K] (D : LaurentValuationData K) {N : ℕ}
    (q : Fin (N+1) → D.ring) (a : D.ring)
    (hq : ∃ j, D.residue (q j) ≠ 0) :
    MvPolynomial.map D.residue (pointSeparatingPolynomial q a) ≠ 0 := by
  rw [point_separating_polynomial_map]
  apply point_separating_polynomial_nonzero
  intro h
  obtain ⟨j, hj⟩ := hq
  exact hj (congrFun h j)
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def parametricSeparatingQuadratic {K : Type} [CommRing K] {N : ℕ}
    (lam : Fin N → K) : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 2) K) :=
  C (X 1) * X 0 ^ 2 - X 0 * (∑ j : Fin N, C (C (lam j)) * X j.succ) +
    ∑ j : Fin N, C (X 0 ^ (j.val+1)) * X j.succ ^ 2

lemma parametric_separating_quadratic_homogeneous {K : Type} [CommRing K] {N : ℕ}
    (lam : Fin N → K) : (parametricSeparatingQuadratic lam).IsHomogeneous 2 := by
  classical
  unfold parametricSeparatingQuadratic
  apply IsHomogeneous.add
  · apply IsHomogeneous.sub
    · simpa only [zero_add] using
        (isHomogeneous_C (Fin (N+1)) (X (1 : Fin 2) : MvPolynomial (Fin 2) K)).mul
          (isHomogeneous_X_pow (0 : Fin (N+1)) 2)
    · have hL : (∑ j : Fin N, C (C (lam j)) * X j.succ :
          MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 2) K)).IsHomogeneous 1 := by
        apply IsHomogeneous.sum
        intro j hj
        simpa only [zero_add] using
          (isHomogeneous_C (Fin (N+1)) (C (lam j) : MvPolynomial (Fin 2) K)).mul
            (isHomogeneous_X (MvPolynomial (Fin 2) K) j.succ)
      exact (isHomogeneous_X (MvPolynomial (Fin 2) K) (0 : Fin (N+1))).mul hL
  · apply IsHomogeneous.sum
    intro j hj
    simpa only [zero_add] using
      (isHomogeneous_C (Fin (N+1)) (X (0 : Fin 2) ^ (j.val+1) : MvPolynomial (Fin 2) K)).mul
        (isHomogeneous_X_pow j.succ 2)

lemma parametric_separating_quadratic_evaluation {K : Type} [CommRing K] {N : ℕ}
    (lam : Fin N → K) (z : Fin (N+1) → K) :
    MvPolynomial.eval (fun j => C (z j)) (parametricSeparatingQuadratic lam) =
      pointSeparatingPolynomial z (∑ j : Fin N, lam j * z j.succ) := by
  classical
  simp only [parametricSeparatingQuadratic, pointSeparatingPolynomial,
    MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
    MvPolynomial.eval_pow, MvPolynomial.eval_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [map_pow, map_mul, map_sum] <;> ring

lemma parametric_separating_quadratic_rescaling {K : Type} [Field K] {N : ℕ}
    (lam : Fin N → K) (z : Fin (N+1) → K) (a : K) :
    pointSeparatingPolynomial (a • z) (∑ j : Fin N, lam j * (a • z) j.succ) =
      C (a ^ 2) * pointSeparatingPolynomial z (∑ j : Fin N, lam j * z j.succ) := by
  classical
  have hsum : (∑ j : Fin N, lam j * (a * z j.succ)) =
      a * ∑ j : Fin N, lam j * z j.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hdiag : (∑ j : Fin N, X (0 : Fin 2) ^ (j.val+1) * C ((a * z j.succ)^2)) =
      C (a^2) * ∑ j : Fin N, X (0 : Fin 2) ^ (j.val+1) * C (z j.succ^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow, map_mul]
    ring
  simp only [pointSeparatingPolynomial, Pi.smul_apply, smul_eq_mul]
  rw [hsum, hdiag, mul_pow, map_mul]
  have hterm : (a * z 0) * (a * ∑ j : Fin N, lam j * z j.succ) =
      a^2 * (z 0 * ∑ j : Fin N, lam j * z j.succ) := by ring
  rw [hterm, map_mul]
  ring
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialResultant {K σ : Type} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) : Polynomial (MvPolynomial σ K) :=
  homogeneousResultant (Fin.lastCases 2 d)
    (Fin.lastCases (MvPolynomial.map Polynomial.C H)
      (fun i => MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) (G i)))

lemma polynomial_resultant_evaluation {K E σ : Type} [CommRing K] [CommRing E] {n : ℕ}
    (f : K →+* E) (t : E) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) :
    Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t) (polynomialResultant d G H) =
      homogeneousResultant (Fin.lastCases 2 d)
        (Fin.lastCases (MvPolynomial.map (MvPolynomial.map f) H)
          (fun i => MvPolynomial.map (MvPolynomial.C : E →+* MvPolynomial σ E)
            (MvPolynomial.map (Polynomial.eval₂RingHom f t) (G i)))) := by
  let φ : Polynomial (MvPolynomial σ K) →+* MvPolynomial σ E :=
    Polynomial.eval₂RingHom (MvPolynomial.map f) (MvPolynomial.C t)
  have hC : φ.comp Polynomial.C = MvPolynomial.map f := by
    apply RingHom.ext
    intro p
    exact Polynomial.eval₂_C _ _
  have hP : φ.comp (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) =
      (MvPolynomial.C : E →+* MvPolynomial σ E).comp (Polynomial.eval₂RingHom f t) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Polynomial.C c)) =
        MvPolynomial.C (f c)
      rw [Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.map_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) Polynomial.X) = MvPolynomial.C t
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  change φ (homogeneousResultant (Fin.lastCases 2 d) _) = _
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.map_map, hC]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.map_map, hP]
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma positive_product_regroup_on {α β R : Type} [CommMonoid R]
    (s : Finset α) (t : Finset β) (r : α → β)
    (hMaps : ∀ x ∈ s, r x ∈ t) (hSurj : ∀ y ∈ t, ∃ x ∈ s, r x = y)
    (μ : α → ℕ) (hμ : ∀ x ∈ s, 0 < μ x) (f : β → R) :
    ∃ M : β → ℕ, (∀ y ∈ t, 0 < M y) ∧
      (∏ x ∈ s, f (r x) ^ μ x) = ∏ y ∈ t, f y ^ M y := by
  classical
  let M : β → ℕ := fun y => ∑ x ∈ s.filter (fun x => r x = y), μ x
  refine ⟨M, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hSurj y hy
    exact lt_of_lt_of_le (hμ x hx) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hx, hxy⟩))
  · symm
    calc
      ∏ y ∈ t, f y ^ M y = ∏ y ∈ t, ∏ x ∈ s.filter (fun x => r x = y), f (r x) ^ μ x := by
        apply Finset.prod_congr rfl
        intro y hy
        rw [show M y = ∑ x ∈ s.filter (fun x => r x = y), μ x from rfl,
          ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = ∏ x ∈ s, f (r x) ^ μ x := Finset.prod_fiberwise_of_maps_to hMaps _
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma finite_zero_resultant_factorization_proof (K : Type) [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
      (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
      (hDegree : ∀ i, (f i).totalDegree ≤ d i)
      (Z : Finset (Fin (n+1) → K))
      (hZ : (Z : Set _) = {z | ∀ i, eval z (f i) = 0})
      (lam : Fin (n+1) → K),
    ∃ (M : (Fin (n+1) → K) → ℕ) (a : K), a ≠ 0 ∧
      (∀ z ∈ Z, 0 < M z) ∧
      trailingCoefficient (0 : Fin 2)
        (polynomialResultant d (homogenizedMonomialPerturbation f d)
          (parametricSeparatingQuadratic lam)).trailingCoeff =
        (C a : MvPolynomial (Fin 2) K) *
          ∏ z ∈ Z, (X 1 - C (∑ j : Fin (n+1), lam j * z j)) ^ M z := by
  classical
  intro n f d hd hDegree Z hZ lam
  obtain ⟨D, hD⟩ := parameterized_resultant_infinity_filter K
  let G := homogenizedMonomialPerturbation f d
  have hG (i : Fin (n+1)) : (G i).IsHomogeneous (d i) :=
    homogenized_monomial_perturbation_homogeneous f d hDegree i
  obtain ⟨S, hSpoly, hS, hnoInf⟩ := homogenized_perturbation_generic_fiber K D n f d hd hDegree
  obtain ⟨μ, Q, a, ha, hμ, hUnit, hQ, hFactor⟩ := hD (n+1) d hd G hG lam hnoInf S hS
  have hfinite : {z : Fin (n+1) → K | ∀ i, eval z (f i) = 0}.Finite := by
    rw [← hZ]
    exact Z.finite_toSet
  have hCover := normalized_perturbation_affine_residues K D (n+1) f d hfinite S hSpoly Q hUnit hQ
  rw [← hZ] at hCover
  let A := S.filter (fun x => D.residue (Q x 0) ≠ 0)
  let r : (Fin (n+1) → AlgebraicLaurentField K) → Fin (n+1) → K :=
    fun x j => D.residue (Q x j.succ) / D.residue (Q x 0)
  have hMaps : ∀ x ∈ A, r x ∈ Z := by
    intro x hx
    change r x ∈ (Z : Set _)
    rw [← hCover]
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, rfl⟩
  have hSurj : ∀ z ∈ Z, ∃ x ∈ A, r x = z := by
    intro z hz
    change z ∈ (Z : Set _) at hz
    rw [← hCover] at hz
    obtain ⟨x, hx, hx0, hzx⟩ := hz
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩, hzx.symm⟩
  let L : (Fin (n+1) → K) → MvPolynomial (Fin 2) K :=
    fun z => X 1 - C (∑ j : Fin (n+1), lam j * z j)
  obtain ⟨M, hM, hRegroup⟩ := positive_product_regroup_on A Z r hMaps hSurj μ
    (fun x hx => hμ x (Finset.mem_filter.mp hx).1) L
  have hLin (x : Fin (n+1) → AlgebraicLaurentField K) :
      (∑ j : Fin (n+1), lam j * D.residue (Q x j.succ)) / D.residue (Q x 0) =
        ∑ j : Fin (n+1), lam j * r x j := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_div_assoc _ _ _
  simp only [hLin] at hFactor
  change trailingCoefficient (0 : Fin 2)
      (polynomialResultant d G (parametricSeparatingQuadratic lam)).trailingCoeff =
      C a * ∏ x ∈ A, L (r x) ^ μ x at hFactor
  refine ⟨M, a, ha, hM, ?_⟩
  change trailingCoefficient (0 : Fin 2)
      (polynomialResultant d G (parametricSeparatingQuadratic lam)).trailingCoeff = _
  rw [hFactor, hRegroup]
end APSCounting893.Main
end Component_30

open APSCounting893.Main
open MvPolynomial
set_option maxHeartbeats 100000
theorem solution (K : Type) [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
      (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
      (hDegree : ∀ i, (f i).totalDegree ≤ d i)
      (Z : Finset (Fin (n+1) → K))
      (hZ : (Z : Set _) = {z | ∀ i, eval z (f i) = 0})
      (lam : Fin (n+1) → K),
    ∃ (M : (Fin (n+1) → K) → ℕ) (a : K), a ≠ 0 ∧
      (∀ z ∈ Z, 0 < M z) ∧
      trailingCoefficient (0 : Fin 2)
        (homogeneousResultant (Fin.lastCases 2 d)
            (Fin.lastCases (MvPolynomial.map
              (Polynomial.C : MvPolynomial (Fin 2) K →+* Polynomial (MvPolynomial (Fin 2) K))
              (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin (n+1+1)) ^ 2 -
              MvPolynomial.X 0 * (∑ j : Fin (n+1), MvPolynomial.C (MvPolynomial.C (lam j)) * MvPolynomial.X j.succ) +
              ∑ j : Fin (n+1), MvPolynomial.C (MvPolynomial.X (0 : Fin 2) ^ (j.val+1)) * MvPolynomial.X j.succ ^ 2))
              (fun i => MvPolynomial.map (Polynomial.mapRingHom
                (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)) (homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
                  MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i)))).trailingCoeff =
        (C a : MvPolynomial (Fin 2) K) *
          ∏ z ∈ Z, (X 1 - C (∑ j : Fin (n+1), lam j * z j)) ^ M z := by
  exact finite_zero_resultant_factorization_proof K

