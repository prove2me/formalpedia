-- Prove2me | solution 1 for APSCounting893.Main.bounded_rational_projection_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:22:41.589621+00:00
-- url     : https://prove2.me/submissions/fec9fcac-763d-4657-a2e5-c882b4acd596

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_d5.hex_36.Def_APSCounting893_Main_RandomReduction
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Tactic
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_ba.hex_75.Thm_APSCounting893_Main_jacobian_independence_criterion
import Theorems.hex_cf.hex_ca.Thm_APSCounting893_Main_output_projection_nonvanishing_certificate
import Theorems.hex_33.hex_27.Thm_APSCounting893_Main_reduced_rational_aps_in_ch
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
import Theorems.hex_8a.hex_1b.Thm_OAI_PiExponent_FormalInterpolation_mvPolynomial_exists_coordinate_transcendence_basis
import Theorems.hex_54.hex_08.Thm_OAI_PiExponent_FormalInterpolation_mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma foldl_add_mapped_sum {α R : Type} [AddMonoid R] (f : α → R) (l : List α) (x : R) :
    l.foldl (fun s a => s+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma variable_basis_product {n : ℕ} (j : Fin n) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then 1 else 0))=
      MvPolynomial.X j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma rational_affine_sparse_valid {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    validSparse .rational (rationalAffineSparse a b) := by
  intro terms hTerms term hTerm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hTerms
  rcases List.mem_cons.mp hTerm with rfl|hTerm
  · simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerm
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma rational_affine_sparse_polynomials {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ)
    (j : Fin m) :
    sparsePolynomials .rational (rationalAffineSparse a b)
      (Fin.cast (rational_affine_sparse_length a b).symm j)=
      MvPolynomial.C (b j)+∑ i : Fin n,MvPolynomial.C (a (j,i))*MvPolynomial.X i := by
  have hGet : (rationalAffineSparse a b)[Fin.cast (rational_affine_sparse_length a b).symm j]=
      ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
        List.ofFn (fun i : Fin n =>
          ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)) := by
    simp only [rationalAffineSparse,Fin.getElem_fin,List.getElem_ofFn]
    rfl
  unfold sparsePolynomials
  rw [hGet,foldl_add_mapped_sum]
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,rational_scalar_eq_head,
    List.headD_cons,pow_zero,Finset.prod_const_one,mul_one,zero_add,Function.comp_def]
  change MvPolynomial.C (b j)+
    ∑ i : Fin n,MvPolynomial.C (a (j,i))*
      (∏ k : Fin n,(MvPolynomial.X k : MvPolynomial (Fin n) ℚ)^(if k=i then 1 else 0))=_
  simp only [variable_basis_product]
  rfl
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_affine_input_circuit_correctness {n r : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin n × Fin r → ℚ) (b : Fin n → ℚ) :
    ValidCircuit .rational (rationalAffineInputCircuit C a b) ∧
      (∀ g∈(rationalAffineInputCircuit C a b).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (rationalAffineInputCircuit C a b).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials .rational (rationalAffineInputCircuit C a b) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i : Fin n => MvPolynomial.C (b i)+
                ∑ k : Fin r,MvPolynomial.C (a (i,k))*MvPolynomial.X k)
              (circuitPolynomials .rational C j) := by
  let S := rationalAffineSparse a b
  let B := sparseToArithmeticCircuit S
  obtain ⟨hB,hBNoDiv,hAPS,hBCount,hBPolys⟩ :=
    sparse_circuit_correctness .rational S (rational_affine_sparse_valid a b)
  have hCount : B.outputs.length=n := hBCount.trans (rational_affine_sparse_length a b)
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness .rational C B hValid hB hNoDiv hBNoDiv hCount
  have hU : (fun i : Fin n => circuitPolynomials .rational B (Fin.cast hCount.symm i))=
      fun i : Fin n => MvPolynomial.C (b i)+
        ∑ k : Fin r,MvPolynomial.C (a (i,k))*MvPolynomial.X k := by
    funext i
    have h := hBPolys (Fin.cast (rational_affine_sparse_length a b).symm i)
    rw [rational_affine_sparse_polynomials] at h
    have hIdx : Fin.cast hBCount.symm (Fin.cast (rational_affine_sparse_length a b).symm i)=
        Fin.cast hCount.symm i := Fin.ext rfl
    change circuitPolynomials .rational B
      (Fin.cast hBCount.symm (Fin.cast (rational_affine_sparse_length a b).symm i))=_ at h
    rw [hIdx] at h
    exact h
  refine ⟨hD,?_,hDCount,?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have h := hDPolys j
    rw [hU] at h
    convert h using 1 <;> congr 1
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma polynomial_linear_substitution {K : Type} [CommSemiring K] {m n : ℕ}
    (U : Fin m → MvPolynomial (Fin n) K) (a : Fin m → K) :
    MvPolynomial.eval₂Hom MvPolynomial.C U
      (∑ k : Fin m,MvPolynomial.C (a k)*MvPolynomial.X k)=
      ∑ k : Fin m,MvPolynomial.C (a k)*U k := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
lemma coefficient_map_substitution {K L : Type} [CommSemiring K] [CommSemiring L] {m n : ℕ}
    (f : K →+* L) (U : Fin m → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin m) K) :
    MvPolynomial.map f (MvPolynomial.eval₂Hom MvPolynomial.C U p)=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.map f (U i)) (MvPolynomial.map f p) := by
  change MvPolynomial.map f ((MvPolynomial.bind₁ U) p)=
    (MvPolynomial.bind₁ (fun i => MvPolynomial.map f (U i))) (MvPolynomial.map f p)
  exact MvPolynomial.map_bind₁ f U p
lemma coefficient_map_linear_sum {K L : Type} [CommSemiring K] [CommSemiring L] {m n : ℕ}
    (f : K →+* L) (U : Fin m → MvPolynomial (Fin n) K) (a : Fin m → K) :
    MvPolynomial.map f (∑ i : Fin m,MvPolynomial.C (a i)*U i)=
      ∑ i : Fin m,MvPolynomial.C (f (a i))*MvPolynomial.map f (U i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,MvPolynomial.map_C]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_linear_output_circuit_correctness {n q : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin q × Fin C.outputs.length → ℚ) :
    ValidCircuit .rational (rationalLinearOutputCircuit C a) ∧
      (∀ g∈(rationalLinearOutputCircuit C a).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (rationalLinearOutputCircuit C a).outputs.length=q,
        ∀ j : Fin q,
          circuitPolynomials .rational (rationalLinearOutputCircuit C a) (Fin.cast hOutCount.symm j)=
            ∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*circuitPolynomials .rational C k := by
  let S := rationalAffineSparse a (fun _ => 0)
  let T := sparseToArithmeticCircuit S
  obtain ⟨hT,hTNoDiv,hAPS,hTCount,hTPolys⟩ :=
    sparse_circuit_correctness .rational S (rational_affine_sparse_valid a (fun _ => 0))
  have hCount : T.outputs.length=q := hTCount.trans (rational_affine_sparse_length a (fun _ => 0))
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness .rational T C hT hValid hTNoDiv hNoDiv rfl
  have hOutCount : (rationalLinearOutputCircuit C a).outputs.length=q := hDCount.trans hCount
  have hTFormula (j : Fin q) :
      circuitPolynomials .rational T (Fin.cast hCount.symm j)=
        ∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*MvPolynomial.X k := by
    have h := hTPolys (Fin.cast (rational_affine_sparse_length a (fun _ => 0)).symm j)
    rw [rational_affine_sparse_polynomials] at h
    have hIdx : Fin.cast hTCount.symm
        (Fin.cast (rational_affine_sparse_length a (fun _ => 0)).symm j)=
        Fin.cast hCount.symm j := Fin.ext rfl
    change circuitPolynomials .rational T
      (Fin.cast hTCount.symm (Fin.cast (rational_affine_sparse_length a (fun _ => 0)).symm j))=_ at h
    rw [hIdx] at h
    have h0 : (MvPolynomial.C (0 : ℚ) : MvPolynomial (Fin C.outputs.length) ℚ)+
        (∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*MvPolynomial.X k)=
        ∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*MvPolynomial.X k := by
      rw [map_zero,zero_add]
    exact h.trans h0
  refine ⟨hD,?_,hOutCount,?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have h := hDPolys (Fin.cast hCount.symm j)
    rw [hTFormula] at h
    have hIdx : Fin.cast hDCount.symm (Fin.cast hCount.symm j)=
        Fin.cast hOutCount.symm j := Fin.ext rfl
    rw [hIdx] at h
    have hEval := polynomial_linear_substitution
      (fun i : Fin C.outputs.length => circuitPolynomials .rational C (Fin.cast rfl i))
      (fun k : Fin C.outputs.length => (a (j,k) : CoefficientPresentation.rational.Field))
    convert h.trans hEval using 1 <;> congr 1
end APSCounting893.Main
end Component_4

section Component_5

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

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def composePolynomialMap {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (G : PolynomialMap K m r) : PolynomialMap K n r :=
  fun j => MvPolynomial.eval₂Hom MvPolynomial.C F (G j)

lemma evaluate_composePolynomialMap {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (G : PolynomialMap K m r) (x : Affine K n) :
    evaluate (composePolynomialMap F G) x = evaluate G (evaluate F x) := by
  funext j
  exact evaluation_substitution F (G j) x

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_affine_input_complex_map {n r : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin n × Fin r → ℚ) (b : Fin n → ℚ) :
    ∃ hCount : (rationalAffineInputCircuit C a b).outputs.length=C.outputs.length,
      ∀ j : Fin C.outputs.length,
        rationalComplexPolynomials (rationalAffineInputCircuit C a b) (Fin.cast hCount.symm j)=
          composePolynomialMap (parameterMap ((fun i k => a (i,k)),b))
            (rationalComplexPolynomials C) j := by
  obtain ⟨hD,hDNoDiv,hCount,hPolys⟩ := rational_affine_input_circuit_correctness C hValid hNoDiv a b
  refine ⟨hCount,?_⟩
  intro j
  let f : CoefficientPresentation.rational.Field →+* ℂ := algebraMap ℚ ℂ
  let U : Fin n → MvPolynomial (Fin r) CoefficientPresentation.rational.Field :=
    fun i => MvPolynomial.C (R := CoefficientPresentation.rational.Field) (b i)+
      ∑ k : Fin r,MvPolynomial.C (R := CoefficientPresentation.rational.Field) (a (i,k))*MvPolynomial.X k
  have hCanonical :
      circuitPolynomials .rational (rationalAffineInputCircuit C a b) (Fin.cast hCount.symm j)=
        MvPolynomial.eval₂Hom MvPolynomial.C U (circuitPolynomials .rational C j) := by
    convert hPolys j using 1 <;> congr 1
  have h := (congrArg (MvPolynomial.map f) hCanonical).trans
    (coefficient_map_substitution f U (circuitPolynomials .rational C j))
  have hU : (fun i : Fin n => MvPolynomial.map f (U i))=
      parameterMap ((fun i k => a (i,k)),b) := by
    funext i
    dsimp only [U,parameterMap]
    rw [map_add,map_sum]
    simp only [map_mul,MvPolynomial.map_C,MvPolynomial.map_X]
    rfl
  rw [hU] at h
  exact h
lemma rational_linear_output_complex_map {n q : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin q × Fin C.outputs.length → ℚ) :
    ∃ hCount : (rationalLinearOutputCircuit C a).outputs.length=q,
      ∀ j : Fin q,
        rationalComplexPolynomials (rationalLinearOutputCircuit C a) (Fin.cast hCount.symm j)=
          ∑ k : Fin C.outputs.length,MvPolynomial.C ((a (j,k) : ℚ) : ℂ)*rationalComplexPolynomials C k := by
  obtain ⟨hD,hDNoDiv,hCount,hPolys⟩ := rational_linear_output_circuit_correctness C hValid hNoDiv a
  refine ⟨hCount,?_⟩
  intro j
  let f : CoefficientPresentation.rational.Field →+* ℂ := algebraMap ℚ ℂ
  have hCanonical :
      circuitPolynomials .rational (rationalLinearOutputCircuit C a) (Fin.cast hCount.symm j)=
        ∑ k : Fin C.outputs.length,
          MvPolynomial.C (R := CoefficientPresentation.rational.Field) (a (j,k))*circuitPolynomials .rational C k := by
    convert hPolys j using 1 <;> congr 1
  have h := (congrArg (MvPolynomial.map f) hCanonical).trans
    (coefficient_map_linear_sum f (circuitPolynomials .rational C)
      (fun k => (a (j,k) : CoefficientPresentation.rational.Field)))
  convert h using 1 <;> congr 1
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main

lemma imageClosure_algDim_cast {n m k : ℕ} (F : PolynomialMap ℂ n m) (h : m=k) :
    RSCapacity.algDim (imageClosure (fun j : Fin k => F (Fin.cast h.symm j))) =
      RSCapacity.algDim (imageClosure F) := by
  subst k
  rfl

lemma ReducedCircuit.rawMap_dimension (I : ReducedCircuit) :
    RSCapacity.algDim (imageClosure I.rawMap.F) = ((I.n : ℕ∞) : WithBot ℕ∞) := by
  exact (imageClosure_algDim_cast (rationalComplexPolynomials I.C) I.outputCount).trans I.dimension

end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma totalDegree_pderiv_lt {K : Type*} [CommRing K] [IsDomain K] {ι : Type*}
    (p : MvPolynomial (ι) K) (i : ι) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hs (e : ι →₀ ℕ) (he : e ∈ (pderiv i p).support) :
      e.sum (fun _ k => k) + 1 ≤ p.totalDegree := by
    have hcoef := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hcoef
    have hq : p.coeff (e + Finsupp.single i 1) ≠ 0 :=
      fun hz => hcoef (by rw [hz, zero_mul])
    have hh := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
    have heq : (e + Finsupp.single i 1).sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    rwa [heq] at hh
  have hd : 0 < p.totalDegree := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr h
    have hh := hs e he
    omega
  have hb : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro e he
    have hh := hs e he
    omega
  omega

lemma eq_C_of_forall_pderiv_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {ι : Type*}
    (p : MvPolynomial (ι) K) (hp : ∀ i, pderiv i p = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext e
  by_cases he : e = 0
  · subst e
    simp
  have hi : ∃ i, e i ≠ 0 := by
    by_contra h
    push Not at h
    exact he (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hi
  have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hre : e - Finsupp.single i 1 + Finsupp.single i 1 = e := tsub_add_cancel_of_le hle
  have hc := congrArg (MvPolynomial.coeff (e - Finsupp.single i 1)) (hp i)
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, hre] at hc
  have hval : (e - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = e i := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hn : (((e - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : K) + 1 ≠ 0 := by
    have hh : (((e - Finsupp.single i 1 : ι →₀ ℕ) i + 1 : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  have hpc : p.coeff e = 0 := (mul_eq_zero.mp hc).resolve_right hn
  simp [MvPolynomial.coeff_C, Ne.symm he, hpc]

lemma pderiv_aeval_chain {K : Type*} [CommRing K] [IsDomain K] {ι κ : Type*} [Fintype ι]
    (F : ι → MvPolynomial (κ) K) (p : MvPolynomial (ι) K) (j : κ) :
    pderiv j (MvPolynomial.aeval F p) =
      ∑ i, MvPolynomial.aeval F (pderiv i p) * pderiv j (F i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp,
      map_add, MvPolynomial.pderiv_X, map_mul, MvPolynomial.aeval_X]
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i, MvPolynomial.aeval F (pderiv i p) * pderiv j (F i)) * F k =
        ∑ i, MvPolynomial.aeval F (pderiv i p) * F k * pderiv j (F i) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h1]
    congr 1
    simp [Pi.single_apply, Finset.mul_sum, mul_assoc]

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma parameterMap_eval_zero {n r : ℕ} (p : SectionParameter n r) :
    evaluate (parameterMap p) (0 : Affine ℂ r) = fun i => (p.2 i : ℂ) := by
  funext i
  simp [evaluate,parameterMap]
lemma parameterMap_pderiv {n r : ℕ} (p : SectionParameter n r) (i : Fin n) (j : Fin r) :
    pderiv j (parameterMap p i)=MvPolynomial.C (p.1 i j : ℂ) := by
  classical
  simp [parameterMap,MvPolynomial.pderiv_X,Pi.single_apply]
lemma parameterMap_jacobian_zero {n r : ℕ} (p : SectionParameter n r)
    (q : MvPolynomial (Fin n) ℂ) (j : Fin r) :
    MvPolynomial.eval (0 : Affine ℂ r)
      (pderiv j (MvPolynomial.aeval (parameterMap p) q)) =
        ∑ a : Fin n, MvPolynomial.eval (fun i => (p.2 i : ℂ)) (pderiv a q)*
          (p.1 a j : ℂ) := by
  classical
  rw [pderiv_aeval_chain]
  simp only [map_sum,map_mul,parameterMap_pderiv,MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro a ha
  have he : MvPolynomial.eval (0 : Affine ℂ r)
      (MvPolynomial.aeval (parameterMap p) (pderiv a q))=
      MvPolynomial.eval (fun i => (p.2 i : ℂ)) (pderiv a q) := by
    change MvPolynomial.eval (0 : Affine ℂ r)
      (MvPolynomial.eval₂Hom MvPolynomial.C (parameterMap p) (pderiv a q))=_
    rw [evaluation_substitution,parameterMap_eval_zero]
  exact congrArg (fun z => z*(p.1 a j : ℂ)) he
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace APSCounting893.Main

lemma polynomial_matrix_det_degree {K : Type} [CommRing K] {σ : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ K)) (D : ℕ)
    (hA : ∀ i j,(A i j).totalDegree≤D) : A.det.totalDegree≤r*D := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  change (((Equiv.Perm.sign e : ℤ) • ∏ i,A (e i) i)).totalDegree≤_
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    (∑ i : Fin r,(A (e i) i).totalDegree) ≤ ∑ _i : Fin r,D := Finset.sum_le_sum (fun i hi => hA _ _)
    _ = r*D := by simp

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_eval₂_bounded_general {K L σ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial σ L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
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
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def directAffineCertificateMatrix {K : Type} [Field K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin n × Fin (r+1)) K) :=
  fun i j => ∑ a : Fin n,
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun l => MvPolynomial.X (l,Fin.last r)) (pderiv a (F i)))*
        MvPolynomial.X (a,j.castSucc)
lemma direct_affine_translation_eval {K : Type} [Field K] {n r : ℕ}
    (s : Fin n × Fin (r+1) → K) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.eval s
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun l => MvPolynomial.X (l,Fin.last r)) p)=
        MvPolynomial.eval (fun l => s (l,Fin.last r)) p := by
  have he : (MvPolynomial.eval s).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun l => MvPolynomial.X (l,Fin.last r)))=
      MvPolynomial.eval (fun l => s (l,Fin.last r)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact RingHom.congr_fun he p
lemma direct_affine_certificate_matrix_eval {K : Type} [Field K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (s : Fin n × Fin (r+1) → K) :
    (directAffineCertificateMatrix F).map (MvPolynomial.eval s)=
      fun i j => ∑ a : Fin n,
        MvPolynomial.eval (fun l => s (l,Fin.last r)) (pderiv a (F i))*s (a,j.castSucc) := by
  ext i j
  simp only [Matrix.map_apply,directAffineCertificateMatrix,map_sum,map_mul,
    direct_affine_translation_eval,MvPolynomial.eval_X]
lemma direct_affine_certificate_degree {K : Type} [Field K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    (directAffineCertificateMatrix F).det.totalDegree ≤ r*d := by
  classical
  apply polynomial_matrix_det_degree
  intro i j
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply (MvPolynomial.totalDegree_mul _ _).trans
  have hDeriv : (pderiv a (F i)).totalDegree ≤ d-1 := by
    by_cases hz : pderiv a (F i)=0
    · simp [hz]
    · have hh := totalDegree_pderiv_lt (F i) a hz
      have hfi := hF i
      omega
  have hSub := totalDegree_eval₂_bounded_general (RingHom.id K)
    (fun l : Fin n => (MvPolynomial.X (l,Fin.last r) : MvPolynomial (Fin n × Fin (r+1)) K))
    1 (fun l => by simp) (pderiv a (F i))
  simp only [RingHom.comp_id,one_mul] at hSub
  have hX : (MvPolynomial.X (a,j.castSucc) : MvPolynomial (Fin n × Fin (r+1)) K).totalDegree=1 := by simp
  omega
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma imageClosure_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (imageClosure F) = RingHom.ker (MvPolynomial.aeval F).toRingHom := by
  rw [imageClosure,vanishingIdeal_zClosure,image_vanishingIdeal_eq_kernel]
  rfl

noncomputable def imageCoordinateAlgebraMap {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : CoordinateRing (imageClosure F) →ₐ[K] MvPolynomial (Fin n) K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval F) (fun p hp => by
    rw [imageClosure_vanishingIdeal_eq_kernel] at hp
    exact hp)

lemma imageCoordinateAlgebraMap_mk {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) :
    imageCoordinateAlgebraMap F (Ideal.Quotient.mk (vanishingIdeal K (imageClosure F)) p) =
      MvPolynomial.aeval F p := rfl

lemma imageCoordinateAlgebraMap_injective {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : Function.Injective (imageCoordinateAlgebraMap F) := by
  apply (injective_iff_map_eq_zero (imageCoordinateAlgebraMap F).toRingHom).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [imageClosure_vanishingIdeal_eq_kernel]
  change MvPolynomial.aeval F p = 0
  change imageCoordinateAlgebraMap F (Ideal.Quotient.mk _ p) = 0 at hx
  rw [imageCoordinateAlgebraMap_mk] at hx
  exact hx

lemma imageCoordinateAlgebraMap_coordinate {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) (j : Fin m) :
    imageCoordinateAlgebraMap F (coordinate (imageClosure F) j) = F j := by
  change imageCoordinateAlgebraMap F (Ideal.Quotient.mk _ (MvPolynomial.X j)) = F j
  rw [imageCoordinateAlgebraMap_mk,MvPolynomial.aeval_X]

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma prime_quotient_dimension_lower_of_independent {m r : ℕ}
    (P : Ideal (MvPolynomial (Fin (m+1)) ℂ)) [P.IsPrime]
    (v : Fin r → MvPolynomial (Fin (m+1)) ℂ ⧸ P) (hv : AlgebraicIndependent ℂ v) :
    ((r : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (m+1)) ℂ ⧸ P) := by
  classical
  let A := MvPolynomial (Fin (m+1)) ℂ ⧸ P
  let L := FractionRing A
  letI : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors A)
  letI : Algebra.EssFiniteType ℂ L := Algebra.EssFiniteType.comp ℂ A L
  let f : A →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ A L
  have hfield := hv.map' (f := f) (IsFractionRing.injective A L)
  have hcard := hfield.cardinalMk_le_trdeg
  have hfinite := trdeg_lt_aleph0 ℂ L
  have hnat := Cardinal.toNat_le_toNat hcard hfinite
  have hn : r ≤ (Algebra.trdeg ℂ L).toNat := by simpa using hnat
  rw [OAI.PiExponent.FormalInterpolation.mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat P]
  exact_mod_cast hn

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma image_dimension_lower_of_independent_coordinates {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1)) (g : Fin r → Fin (m+1))
    (hF : AlgebraicIndependent ℂ (F ∘ g)) :
    ((r : ℕ∞) : WithBot ℕ∞) ≤ RSCapacity.algDim (imageClosure F) := by
  classical
  let P := vanishingIdeal ℂ (imageClosure F)
  letI : P.IsPrime := irreducibleAffine_ideal_prime (irreducibleAffine_imageClosure F)
  have hcoord : AlgebraicIndependent ℂ (fun i => coordinate (imageClosure F) (g i)) := by
    apply AlgebraicIndependent.of_comp (imageCoordinateAlgebraMap F)
    have he : (imageCoordinateAlgebraMap F ∘ (fun i => coordinate (imageClosure F) (g i))) = F ∘ g := by
      funext i
      exact imageCoordinateAlgebraMap_coordinate F (g i)
    rw [he]
    exact hF
  exact prime_quotient_dimension_lower_of_independent P _ hcoord

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma closed_subset_eq_of_dimension {K : Type} [Field K] {m r : ℕ}
    (X Y : Set (Affine K m)) (hX : RSCapacity.IsAlgSet X) (hY : IrreducibleAffine Y)
    (hXY : X ⊆ Y) (hYdim : RSCapacity.algDim Y = ((r : ℕ∞) : WithBot ℕ∞))
    (hXdim : ((r : ℕ∞) : WithBot ℕ∞) ≤ RSCapacity.algDim X) : X = Y := by
  classical
  let I := vanishingIdeal K Y
  let J := vanishingIdeal K X
  have hIJ : I ≤ J := vanishingIdeal_anti_mono hXY
  have heq : I = J := by
    by_contra hne
    have hlt : I < J := lt_of_le_of_ne hIJ hne
    obtain ⟨p,hpJ,hpI⟩ := SetLike.exists_of_lt hlt
    letI : I.IsPrime := irreducibleAffine_ideal_prime hY
    let f : (Polynomials K m ⧸ I) →+* (Polynomials K m ⧸ J) := Ideal.Quotient.factor hIJ
    have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hIJ
    have hpn : Ideal.Quotient.mk I p ≠ 0 := fun h => hpI (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hzero : f (Ideal.Quotient.mk I p) = 0 := by
      rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
      exact hpJ
    have hd := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hpn) hzero
    change ringKrullDim (Polynomials K m ⧸ I) = ((r : ℕ∞) : WithBot ℕ∞) at hYdim
    change ((r : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Polynomials K m ⧸ J) at hXdim
    have hh := (add_le_add hXdim le_rfl).trans hd
    rw [hYdim] at hh
    have hbad : r+1 ≤ r := by exact_mod_cast hh
    omega
  rw [isAlgSet_eq_zeroLocus hX,isAlgSet_eq_zeroLocus hY.2.1]
  exact congrArg (MvPolynomial.zeroLocus K) heq.symm

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma imageClosure_compose_subset {K : Type} [Field K] {n a m : ℕ}
    (P : PolynomialMap K a n) (F : PolynomialMap K n m) :
    imageClosure (composePolynomialMap P F) ⊆ imageClosure F := by
  apply MvPolynomial.zeroLocus_anti_mono
  apply MvPolynomial.vanishingIdeal_anti_mono
  rintro y ⟨x,rfl⟩
  exact ⟨evaluate P x,(evaluate_composePolynomialMap P F x).symm⟩

lemma imageClosure_section_eq_of_independent_coordinates {n a m r : ℕ}
    (P : PolynomialMap ℂ a n) (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F) = ((r : ℕ∞) : WithBot ℕ∞))
    (g : Fin r → Fin (m+1))
    (hG : AlgebraicIndependent ℂ ((composePolynomialMap P F) ∘ g)) :
    imageClosure (composePolynomialMap P F) = imageClosure F := by
  apply closed_subset_eq_of_dimension
  · exact (irreducibleAffine_imageClosure _).2.1
  · exact irreducibleAffine_imageClosure F
  · exact imageClosure_compose_subset P F
  · exact hdim
  · exact image_dimension_lower_of_independent_coordinates _ g hG

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma direct_affine_section_criterion {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞))
    (g : Fin r → Fin (m+1)) (s : Fin n × Fin (r+1) → ℚ)
    (hs : MvPolynomial.eval (fun a => (s a : ℂ))
      (directAffineCertificateMatrix (F ∘ g)).det≠0) :
    imageClosure (composePolynomialMap
      (parameterMap ((fun i j => s (i,j.castSucc)),(fun i => s (i,Fin.last r)))) F)=
        imageClosure F := by
  classical
  let p : SectionParameter n r :=
    ((fun i j => s (i,j.castSucc)),(fun i => s (i,Fin.last r)))
  let H := composePolynomialMap (parameterMap p) F
  have hMatrix : (Matrix.of (fun i j : Fin r => pderiv j ((H ∘ g) i))).map
      (MvPolynomial.eval (0 : Affine ℂ r))=
      (directAffineCertificateMatrix (F ∘ g)).map
        (MvPolynomial.eval (fun a => (s a : ℂ))) := by
    rw [direct_affine_certificate_matrix_eval]
    ext i j
    change MvPolynomial.eval (0 : Affine ℂ r)
      (pderiv j (MvPolynomial.aeval (parameterMap p) (F (g i))))=_
    rw [parameterMap_jacobian_zero]
    rfl
  have hDet : (Matrix.of (fun i j : Fin r => pderiv j ((H ∘ g) i))).det≠0 := by
    intro hz
    apply hs
    rw [RingHom.map_det]
    change ((directAffineCertificateMatrix (F ∘ g)).map
      (MvPolynomial.eval (fun a => (s a : ℂ)))).det=0
    rw [←hMatrix]
    have he := congrArg (MvPolynomial.eval (0 : Affine ℂ r)) hz
    rw [RingHom.map_det,map_zero] at he
    exact he
  apply imageClosure_section_eq_of_independent_coordinates _ F hdim g
  apply (jacobian_independence_criterion _).mpr
  exact ⟨id,Function.injective_id,hDet⟩
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma direct_affine_certificate_nonzero {K : Type} [Field K] [Infinite K] {n r : ℕ}
    (F : Fin r → MvPolynomial (Fin n) K) (j : Fin r → Fin n)
    (hJ : (Matrix.of (fun i l => pderiv (j l) (F i))).det≠0) :
    (directAffineCertificateMatrix F).det≠0 := by
  classical
  obtain ⟨x,hx⟩ : ∃ x : Fin n → K,
      MvPolynomial.eval x (Matrix.of (fun i l => pderiv (j l) (F i))).det≠0 := by
    by_contra hh
    push Not at hh
    apply hJ
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  let s : Fin n × Fin (r+1) → K := fun a =>
    Fin.lastCases (x a.1) (fun l => if a.1=j l then 1 else 0) a.2
  have hTranslation : (fun a => s (a,Fin.last r))=x := by
    funext a
    simp only [s,Fin.lastCases_last]
  have hMatrix :
      (directAffineCertificateMatrix F).map (MvPolynomial.eval s)=
        (Matrix.of (fun i l => pderiv (j l) (F i))).map (MvPolynomial.eval x) := by
    rw [direct_affine_certificate_matrix_eval,hTranslation]
    ext i l
    simp [s,Matrix.map_apply,Matrix.of_apply]
  intro hz
  apply hx
  rw [RingHom.map_det]
  change ((Matrix.of (fun i l => pderiv (j l) (F i))).map (MvPolynomial.eval x)).det=0
  rw [←hMatrix]
  have he := congrArg (MvPolynomial.eval s) hz
  rw [RingHom.map_det,map_zero] at he
  exact he
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma exists_independent_image_coordinates {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F) = ((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ g : Fin r → Fin (m+1), Function.Injective g ∧ AlgebraicIndependent ℂ (F ∘ g) := by
  classical
  let S := MvPolynomial (Fin (m+1)) ℂ
  let R := MvPolynomial (Fin n) ℂ
  let P : Ideal S := RingHom.ker (MvPolynomial.aeval F).toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s,hind,hcard⟩ := OAI.PiExponent.FormalInterpolation.mvPolynomial_exists_coordinate_transcendence_basis P
  have hDim := OAI.PiExponent.FormalInterpolation.mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat P
  have hP : vanishingIdeal ℂ (imageClosure F) = P := by
    rw [imageClosure,vanishingIdeal_zClosure,image_vanishingIdeal_eq_kernel]
    rfl
  change ringKrullDim (S ⧸ vanishingIdeal ℂ (imageClosure F)) = ((r : ℕ∞) : WithBot ℕ∞) at hdim
  rw [hP] at hdim
  have htr : (Algebra.trdeg ℂ (FractionRing (S ⧸ P))).toNat = r := by
    exact_mod_cast hDim.symm.trans hdim
  have hsr : s.card = r := hcard.trans htr
  let f₀ : (S ⧸ P) →ₐ[ℂ] FractionRing (S ⧸ P) := IsScalarTower.toAlgHom ℂ (S ⧸ P) _
  have he (i : s) : f₀ (Ideal.Quotient.mk P (MvPolynomial.X i.1)) =
      algebraMap S (FractionRing (S ⧸ P)) (MvPolynomial.X i.1) := by
    dsimp only [f₀]
    rw [IsScalarTower.toAlgHom_apply,IsScalarTower.algebraMap_apply S (S ⧸ P) (FractionRing (S ⧸ P))]
    rfl
  have hquot : AlgebraicIndependent ℂ (fun i : s => Ideal.Quotient.mk P (MvPolynomial.X i.1)) := by
    apply AlgebraicIndependent.of_comp f₀
    have hef : (f₀ ∘ (fun i : s => Ideal.Quotient.mk P (MvPolynomial.X i.1))) =
        fun i : s => algebraMap S (FractionRing (S ⧸ P)) (MvPolynomial.X i.1) := funext he
    rw [hef]
    exact hind
  let f : (S ⧸ P) →ₐ[ℂ] R := Ideal.Quotient.liftₐ P (MvPolynomial.aeval F) (fun p hp => hp)
  have hfapp (p : S) : f (Ideal.Quotient.mk P p) = MvPolynomial.aeval F p := rfl
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f.toRingHom).mpr
    intro x hx
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change MvPolynomial.aeval F p = 0
    change f (Ideal.Quotient.mk P p) = 0 at hx
    rw [hfapp] at hx
    exact hx
  have hindF : AlgebraicIndependent ℂ (fun i : s => F i.1) := by
    have hh := hquot.map' hf
    have hefun : (f ∘ (fun i : s => Ideal.Quotient.mk P (MvPolynomial.X i.1))) =
        fun i : s => F i.1 := by
      funext i
      change f (Ideal.Quotient.mk P (MvPolynomial.X i.1)) = F i.1
      rw [hfapp,MvPolynomial.aeval_X]
    rw [hefun] at hh
    exact hh
  let e : Fin r ≃ s := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin,Fintype.card_coe] using hsr.symm)
  refine ⟨fun i => (e i).1,Subtype.val_injective.comp e.injective,?_⟩
  exact hindF.comp e e.injective

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma direct_affine_section_certificate {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ q : MvPolynomial (Fin n × Fin (r+1)) ℂ,
      q≠0 ∧ q.totalDegree ≤ r*inputDegree F ∧
      ∀ s : Fin n × Fin (r+1) → ℚ,
        MvPolynomial.eval (fun a => (s a : ℂ)) q≠0 →
        imageClosure (fun i => MvPolynomial.eval₂Hom MvPolynomial.C
          (parameterMap ((fun a j => s (a,j.castSucc)),(fun a => s (a,Fin.last r)))) (F i))=
          imageClosure F := by
  classical
  obtain ⟨g,hg,hInd⟩ := exists_independent_image_coordinates F hdim
  obtain ⟨j,hj,hJ⟩ := (jacobian_independence_criterion (F ∘ g)).mp hInd
  refine ⟨(directAffineCertificateMatrix (F ∘ g)).det,
    direct_affine_certificate_nonzero _ j hJ,?_,?_⟩
  · apply direct_affine_certificate_degree _ (inputDegree F) (le_max_left _ _)
    intro i
    exact (Finset.le_sup (f:=fun i => (F i).totalDegree)
      (Finset.mem_univ (g i))).trans (le_max_right _ _)
  · intro s hs
    exact direct_affine_section_criterion F hdim g s hs
end APSCounting893.Main
end Component_22

section Component_23

set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial Finset Fintype
namespace APSCounting893.Main

open Classical in
lemma finite_grid_success_lower_bound {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (hp : p ≠ 0) (B : Finset R) (hB : B.Nonempty)
    (D : ℕ) (hD : p.totalDegree ≤ D) (Good : (Fin n → R) → Prop)
    (hgood : ∀ x ∈ piFinset (fun _ : Fin n => B), MvPolynomial.eval x p ≠ 0 → Good x) :
    ((piFinset (fun _ : Fin n => B)).filter Good).card / (B.card ^ n : ℝ) ≥
      1 - (D : ℝ) / B.card := by
  classical
  have hs := MvPolynomial.schwartz_zippel_totalDegree hp B
  have hsR : (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p = 0)).card : ℝ) /
      (B.card ^ n : ℝ) ≤ (p.totalDegree : ℝ) / B.card := by
    have hh := (NNRat.cast_le (K := ℝ)).mpr hs
    simpa only [NNRat.cast_div,NNRat.cast_pow,NNRat.cast_natCast] using hh
  have hcard : (piFinset (fun _ : Fin n => B)).card = B.card ^ n := by simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := piFinset (fun _ : Fin n => B)) (p := fun x => MvPolynomial.eval x p = 0)
  have hle : ((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p ≠ 0)).card ≤
      ((piFinset (fun _ : Fin n => B)).filter Good).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hne⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,hgood x hx hne⟩
  have hden : (0 : ℝ) < B.card ^ n := by positivity
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsplitR :
      (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p = 0)).card : ℝ) +
      (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p ≠ 0)).card : ℝ) =
        (B.card ^ n : ℝ) := by exact_mod_cast (hsplit.trans hcard)
  have hleR :
      (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p ≠ 0)).card : ℝ) ≤
      (((piFinset (fun _ : Fin n => B)).filter Good).card : ℝ) := by exact_mod_cast hle
  have hdeg : (p.totalDegree : ℝ) / B.card ≤ (D : ℝ) / B.card := by gcongr
  have hbound := hsR.trans hdeg
  apply (le_div_iff₀ hden).mpr
  have hh := (div_le_iff₀ hden).mp hbound
  have htmp : (1-(D : ℝ)/B.card)*(B.card^n : ℝ) =
      (B.card^n : ℝ) - ((D : ℝ)/B.card)*(B.card^n : ℝ) := by ring
  rw [htmp]
  linarith

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma exists_nat_grid_eval_ne_zero {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (p : MvPolynomial σ K) (hp : p≠0) (D : ℕ) (hD : p.totalDegree ≤ D) :
    ∃ x : σ → ℕ, (∀ i, x i ≤ D) ∧ MvPolynomial.eval (fun i => (x i : K)) p≠0 := by
  classical
  let e := Fintype.equivFin σ
  let P := MvPolynomial.rename e p
  have hP : P≠0 := fun hz => hp (MvPolynomial.rename_injective _ e.injective hz)
  let B : Finset K := (Finset.range (D+1)).image (fun a : ℕ => (a : K))
  have hB : B.Nonempty := by
    refine ⟨0,Finset.mem_image.mpr ⟨0,by simp,by simp⟩⟩
  have hCard : B.card=D+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have hProb := finite_grid_success_lower_bound P hP B hB D
    ((MvPolynomial.totalDegree_rename_le e p).trans hD)
    (fun z => MvPolynomial.eval z P≠0) (fun _ _ hz => hz)
  have hPos : (0 : ℝ) < 1-(D : ℝ)/(D+1) := by
    have hh : (D : ℝ)/(D+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hGood : 0 < ((Fintype.piFinset (fun _ : Fin (Fintype.card σ) => B)).filter
      (fun z => MvPolynomial.eval z P≠0)).card := by
    by_contra hz
    have he : ((Fintype.piFinset (fun _ : Fin (Fintype.card σ) => B)).filter
      (fun z => MvPolynomial.eval z P≠0)).card=0 := by omega
    have hProb' : (((Fintype.piFinset (fun _ : Fin (Fintype.card σ) => B)).filter
      (fun z => MvPolynomial.eval z P≠0)).card : ℝ)/(B.card^(Fintype.card σ) : ℝ) ≥
        1-(D : ℝ)/B.card := by
      convert hProb using 1 <;> congr
    rw [he,hCard] at hProb'
    have hh : (0 : ℝ) ≥ 1-(D : ℝ)/(D+1) := by
      simpa only [Nat.cast_zero,zero_div,Nat.cast_add,Nat.cast_one] using hProb' 
    exact (not_le_of_gt hPos) hh
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hGood
  obtain ⟨hz,hEval⟩ := Finset.mem_filter.mp hz
  have hLift (i : Fin (Fintype.card σ)) :
      ∃ a : ℕ, a ≤ D ∧ (a : K)=z i := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hz i)
    exact ⟨a,by have hh := Finset.mem_range.mp ha;omega,he⟩
  choose a ha he using hLift
  refine ⟨fun i => a (e i),fun i => ha (e i),?_⟩
  have hFunctions : (fun i : σ => (a (e i) : K))=z ∘ e := by
    funext i
    exact he (e i)
  rw [hFunctions]
  simpa only [P,MvPolynomial.eval_rename] using hEval
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma parameterMap_totalDegree_le {n r : ℕ} (p : SectionParameter n r) (i : Fin n) :
    (parameterMap p i).totalDegree ≤ 1 := by
  classical
  unfold parameterMap
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma bounded_direct_affine_section {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ s : Fin n × Fin (r+1) → ℕ, (∀ a, s a ≤ r*inputDegree F) ∧
      imageClosure (composePolynomialMap
        (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
          (fun a => (s (a,Fin.last r) : ℚ)))) F)=imageClosure F := by
  classical
  obtain ⟨q,hq,hDegree,hGood⟩ := direct_affine_section_certificate F hdim
  obtain ⟨s,hs,hEval⟩ := exists_nat_grid_eval_ne_zero q hq _ hDegree
  refine ⟨s,hs,?_⟩
  apply hGood (fun a => (s a : ℚ))
  simpa only [Rat.cast_natCast] using hEval
lemma inputDegree_affine_restriction_le {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (p : SectionParameter n r) :
    inputDegree (composePolynomialMap (parameterMap p) F) ≤ inputDegree F := by
  classical
  apply max_le (le_max_left _ _)
  apply Finset.sup_le
  intro i hi
  have hSub := totalDegree_eval₂_bounded_general (RingHom.id ℂ) (parameterMap p) 1
    (parameterMap_totalDegree_le p) (F i)
  have hFi : (F i).totalDegree ≤ inputDegree F :=
    (Finset.le_sup (f:=fun a => (F a).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hSub' : (composePolynomialMap (parameterMap p) F i).totalDegree ≤ (F i).totalDegree := by
    simpa only [composePolynomialMap,RingHom.comp_id,one_mul] using hSub
  exact hSub'.trans hFi
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma hasAPS_reindex_outputs {n m k : ℕ} (F : PolynomialMap ℂ n m) (h : m=k) :
    hasAPS (fun j : Fin k => F (Fin.cast h.symm j)) ↔ hasAPS F := by
  subst k
  rfl
lemma input_degree_reindex_outputs {n m k : ℕ} (F : PolynomialMap ℂ n m) (h : m=k) :
    inputDegree (fun j : Fin k => F (Fin.cast h.symm j))=inputDegree F := by
  subst k
  rfl
lemma rational_affine_input_model {n r : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin n × Fin r → ℚ) (b : Fin n → ℚ) :
    let D := rationalAffineInputCircuit C a b
    let G := composePolynomialMap (parameterMap ((fun i k => a (i,k)),b)) (rationalComplexPolynomials C)
    (hasAPS (rationalComplexPolynomials D) ↔ hasAPS G) ∧
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials D))=
        RSCapacity.algDim (imageClosure G) ∧
      inputDegree (rationalComplexPolynomials D) ≤ inputDegree (rationalComplexPolynomials C) := by
  obtain ⟨hCount,hFamily⟩ := rational_affine_input_complex_map C hValid hNoDiv a b
  have hEq := funext hFamily
  have hAPS := hasAPS_reindex_outputs (rationalComplexPolynomials (rationalAffineInputCircuit C a b)) hCount
  have hDim := imageClosure_algDim_cast (rationalComplexPolynomials (rationalAffineInputCircuit C a b)) hCount
  have hDegree := input_degree_reindex_outputs
    (rationalComplexPolynomials (rationalAffineInputCircuit C a b)) hCount
  rw [hEq] at hAPS hDim hDegree
  refine ⟨hAPS.symm,hDim.symm,?_⟩
  rw [←hDegree]
  exact inputDegree_affine_restriction_le (rationalComplexPolynomials C) ((fun i k => a (i,k)),b)
lemma rational_linear_output_model {n q : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin q × Fin C.outputs.length → ℚ) :
    let E := rationalLinearOutputCircuit C a
    let H : PolynomialMap ℂ n q := fun i =>
      ∑ k : Fin C.outputs.length,MvPolynomial.C ((a (i,k) : ℚ) : ℂ)*rationalComplexPolynomials C k
    (hasAPS (rationalComplexPolynomials E) ↔ hasAPS H) ∧
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials E))=
        RSCapacity.algDim (imageClosure H) := by
  obtain ⟨hCount,hFamily⟩ := rational_linear_output_complex_map C hValid hNoDiv a
  have hEq := funext hFamily
  have hAPS := hasAPS_reindex_outputs (rationalComplexPolynomials (rationalLinearOutputCircuit C a)) hCount
  have hDim := imageClosure_algDim_cast (rationalComplexPolynomials (rationalLinearOutputCircuit C a)) hCount
  rw [hEq] at hAPS hDim
  exact ⟨hAPS.symm,hDim.symm⟩
lemma bounded_direct_affine_section_general {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (hrm : r < m)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ s : Fin n × Fin (r+1) → ℕ,(∀ a,s a≤r*inputDegree F) ∧
      imageClosure (composePolynomialMap
        (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
          (fun a => (s (a,Fin.last r) : ℚ)))) F)=imageClosure F := by
  cases m with
  | zero => omega
  | succ m => exact bounded_direct_affine_section F hdim
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma reduced_projection_oracle {L : Language}
    (hL : ∀ I : ReducedCircuit,L I.C.encode ↔ hasAPS I.rawMap.F)
    {r : ℕ} (C : ArithmeticCircuit r) (hr : 0 < r)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (A : Fin (r+1) × Fin C.outputs.length → ℚ)
    (hDim : RSCapacity.algDim
      (imageClosure (rationalComplexPolynomials (rationalLinearOutputCircuit C A)))=
        ((r : ℕ∞) : WithBot ℕ∞)) :
    L (rationalLinearOutputCircuit C A).encode ↔
      hasAPS (fun i : Fin (r+1) =>
        ∑ j : Fin C.outputs.length,MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*rationalComplexPolynomials C j) := by
  obtain ⟨hE,hENoDiv,hECount,hEPolys⟩ := rational_linear_output_circuit_correctness C hValid hNoDiv A
  obtain ⟨hCount,hFamily⟩ := rational_linear_output_complex_map C hValid hNoDiv A
  let E := rationalLinearOutputCircuit C A
  let I : ReducedCircuit :=
    { n := r
      positive := hr
      C := E
      outputCount := hCount
      valid := hE
      divisionFree := by
        intro g hg
        have h := hENoDiv g hg
        cases g <;> first | trivial | exact h
      dimension := hDim }
  have h := hL I
  change L E.encode ↔ hasAPS
    (fun j : Fin (r+1) => rationalComplexPolynomials E (Fin.cast hCount.symm j)) at h
  rw [funext hFamily] at h
  exact h
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma rational_circuit_input_degree_bound {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    inputDegree (rationalComplexPolynomials C)≤2^C.gates.length := by
  apply max_le
  · exact Nat.one_le_pow _ _ (by decide)
  · apply Finset.sup_le
    intro j _
    exact (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational C j)).trans
      ((divisionFree_circuitPolynomials_totalDegree_le .rational C hValid hNoDiv j).trans
        (outputFormalDegree_le_exponential C j))
end APSCounting893.Main
end Component_37

section Component_38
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
end Component_38

section Component_39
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
end Component_39

section Component_40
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
end Component_40

section Component_41
set_option autoImplicit false
namespace APSCounting893.Main
lemma rational_polynomial_aps_iff_complex {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℚ) :
    PolynomialAPS CoefficientPresentation.rational F ↔
      hasAPS (fun i => MvPolynomial.map (algebraMap ℚ ℂ) (F i)) := by
  have hAlg := origin_image_closure_base_extension (E:=AlgebraicClosure ℚ) F
  have hComplex := origin_image_closure_base_extension (E:=ℂ) F
  have hModel : PolynomialAPS CoefficientPresentation.rational F ↔
      (0 : Affine (AlgebraicClosure ℚ) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i)) := by
    change (0 : Affine (AlgebraicClosure ℚ) m) ∈ RSCapacity.zClosure
      (Set.range (fun x i => MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (F i))) ↔
      (0 : Affine (AlgebraicClosure ℚ) m) ∈ imageClosure _
    have he : evaluate (fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i))=
        (fun x i => MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (F i)) := by
      funext x i
      exact MvPolynomial.eval_map _ _ _
    rw [imageClosure,he]
  exact hModel.trans (hAlg.trans hComplex.symm)
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma prime_quotient_dimension_mono {m n : ℕ}
    (P : Ideal (MvPolynomial (Fin (m+1)) ℂ)) [P.IsPrime]
    (Q : Ideal (MvPolynomial (Fin (n+1)) ℂ)) [Q.IsPrime]
    (f : (MvPolynomial (Fin (m+1)) ℂ ⧸ P) →ₐ[ℂ] (MvPolynomial (Fin (n+1)) ℂ ⧸ Q))
    (hf : Function.Injective f) :
    ringKrullDim (MvPolynomial (Fin (m+1)) ℂ ⧸ P) ≤ ringKrullDim (MvPolynomial (Fin (n+1)) ℂ ⧸ Q) := by
  classical
  let A := MvPolynomial (Fin (m+1)) ℂ ⧸ P
  let B := MvPolynomial (Fin (n+1)) ℂ ⧸ Q
  let L := FractionRing A
  let M := FractionRing B
  let g : A →ₐ[ℂ] M := (IsScalarTower.toAlgHom ℂ B M).comp f
  have hg : Function.Injective g := (IsFractionRing.injective B M).comp hf
  let h : L →ₐ[ℂ] M := IsFractionRing.liftAlgHom hg
  have hh := trdeg_le_of_injective h h.injective
  letI : Algebra.EssFiniteType B M := Algebra.EssFiniteType.of_isLocalization M (nonZeroDivisors B)
  letI : Algebra.EssFiniteType ℂ M := Algebra.EssFiniteType.comp ℂ B M
  have hnat := Cardinal.toNat_le_toNat hh (trdeg_lt_aleph0 ℂ M)
  rw [OAI.PiExponent.FormalInterpolation.mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat P,
    OAI.PiExponent.FormalInterpolation.mvPolynomial_quotient_dimension_eq_fraction_field_trdeg_toNat Q]
  exact_mod_cast hnat

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma aeval_composePolynomialMap {K : Type} [Field K] {n m t : ℕ}
    (F : PolynomialMap K n m) (P : PolynomialMap K m t) (p : Polynomials K t) :
    MvPolynomial.aeval F (MvPolynomial.aeval P p) = MvPolynomial.aeval (composePolynomialMap F P) p := by
  have hh : composePolynomialMap F P = fun i => MvPolynomial.aeval F (P i) := by
    funext i
    simp only [composePolynomialMap,aeval_def,MvPolynomial.algebraMap_eq]
    rfl
  rw [hh]
  exact MvPolynomial.comp_aeval_apply P (MvPolynomial.aeval F) p

noncomputable def polynomialImageCoordinateMap {K : Type} [Field K] [Infinite K] {n m t : ℕ}
    (F : PolynomialMap K n m) (P : PolynomialMap K m t) :
    CoordinateRing (imageClosure (composePolynomialMap F P)) →ₐ[K] CoordinateRing (imageClosure F) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (MvPolynomial.aeval P)) (by
    intro p hp
    change Ideal.Quotient.mk (vanishingIdeal K (imageClosure F)) (MvPolynomial.aeval P p) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [imageClosure_vanishingIdeal_eq_kernel]
    change MvPolynomial.aeval F (MvPolynomial.aeval P p) = 0
    rw [aeval_composePolynomialMap]
    rw [imageClosure_vanishingIdeal_eq_kernel] at hp
    exact hp)

lemma polynomialImageCoordinateMap_injective {K : Type} [Field K] [Infinite K] {n m t : ℕ}
    (F : PolynomialMap K n m) (P : PolynomialMap K m t) :
    Function.Injective (polynomialImageCoordinateMap F P) := by
  apply (injective_iff_map_eq_zero (polynomialImageCoordinateMap F P).toRingHom).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [imageClosure_vanishingIdeal_eq_kernel]
  change MvPolynomial.aeval (composePolynomialMap F P) p = 0
  rw [← aeval_composePolynomialMap]
  have hh : Ideal.Quotient.mk (vanishingIdeal K (imageClosure F)) (MvPolynomial.aeval P p) = 0 := hx
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hh
  rw [imageClosure_vanishingIdeal_eq_kernel] at hm
  exact hm

lemma image_dimension_compose_le {n m t : ℕ}
    (F : PolynomialMap ℂ n (m+1)) (P : PolynomialMap ℂ (m+1) (t+1)) :
    RSCapacity.algDim (imageClosure (composePolynomialMap F P)) ≤ RSCapacity.algDim (imageClosure F) := by
  let I := vanishingIdeal ℂ (imageClosure (composePolynomialMap F P))
  let J := vanishingIdeal ℂ (imageClosure F)
  letI : I.IsPrime := irreducibleAffine_ideal_prime (irreducibleAffine_imageClosure _)
  letI : J.IsPrime := irreducibleAffine_ideal_prime (irreducibleAffine_imageClosure _)
  exact prime_quotient_dimension_mono I J (polynomialImageCoordinateMap F P) (polynomialImageCoordinateMap_injective F P)

lemma polynomialImage_maps_closure {K : Type} [Field K] {n m t : ℕ}
    (F : PolynomialMap K n m) (P : PolynomialMap K m t) :
    evaluate P '' imageClosure F ⊆ imageClosure (composePolynomialMap F P) := by
  rintro y ⟨x,hx,rfl⟩ p hp
  have hvan : MvPolynomial.aeval P p ∈ vanishingIdeal K (Set.range (evaluate F)) := by
    intro z hz
    obtain ⟨u,rfl⟩ := hz
    have hh := hp (evaluate (composePolynomialMap F P) u) (Set.mem_range_self u)
    rw [evaluate_composePolynomialMap] at hh
    exact (evaluation_substitution P p (evaluate F u)).trans hh
  have hh := hx (MvPolynomial.aeval P p) hvan
  exact (evaluation_substitution P p x).symm.trans hh

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def outputProjection {K : Type} [Field K] {m r : ℕ}
    (A : Fin (r+1) × Fin m → K) : PolynomialMap K m (r+1) :=
  fun i => ∑ j, MvPolynomial.C (A (i,j)) * MvPolynomial.X j

lemma outputProjection_composite {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (A : Fin (r+1) × Fin m → K) (i : Fin (r+1)) :
    composePolynomialMap F (outputProjection A) i = ∑ j, MvPolynomial.C (A (i,j)) * F j := by
  classical
  simp [composePolynomialMap,outputProjection]


end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma hasAPS_output_projection {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (A : Fin (r+1) × Fin m → ℂ) (h : hasAPS F) :
    hasAPS (fun i => ∑ j, MvPolynomial.C (A (i,j))*F j) := by
  classical
  have hZero : evaluate (outputProjection A) (0 : Affine ℂ m)=0 := by
    funext i
    simp [evaluate,outputProjection]
  have hImage : evaluate (outputProjection A) (0 : Affine ℂ m) ∈
      imageClosure (composePolynomialMap F (outputProjection A)) :=
    polynomialImage_maps_closure F _ ⟨0,h,rfl⟩
  rw [hZero] at hImage
  change (0 : Affine ℂ (r+1)) ∈ imageClosure _
  rw [←funext (outputProjection_composite F A)]
  exact hImage
lemma bounded_output_projection {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (hr : 0 < r) (hrm : r < m)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ A : Fin (r+1) × Fin m → ℕ,
      (∀ a, A a ≤ (r+1)*(inputDegree F)^r) ∧
      RSCapacity.algDim (imageClosure
        (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j))=((r : ℕ∞) : WithBot ℕ∞) ∧
      (hasAPS F ↔ hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j)) := by
  classical
  obtain ⟨q,hq,hDegree,hGood⟩ := output_projection_nonvanishing_certificate F hr hrm hdim
  obtain ⟨A,hA,hEval⟩ := exists_nat_grid_eval_ne_zero q hq _ hDegree
  refine ⟨A,hA,?_⟩
  apply hGood (fun a => (A a : ℚ))
  simpa only [Rat.cast_natCast] using hEval
lemma hasAPS_iff_all_bounded_full_dimension_projections {n m r : ℕ}
    (F : PolynomialMap ℂ n m) (hr : 0 < r) (hrm : r < m)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞))
    (D : ℕ) (hD : (r+1)*(inputDegree F)^r ≤ D) :
    hasAPS F ↔ ∀ A : Fin (r+1) × Fin m → ℕ, (∀ a, A a ≤ D) →
      RSCapacity.algDim (imageClosure
        (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j))=((r : ℕ∞) : WithBot ℕ∞) →
      hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j) := by
  constructor
  · intro h A _ _
    exact hasAPS_output_projection F (fun a => ((A a : ℚ) : ℂ)) h
  · intro h
    obtain ⟨A,hA,hDim,hAPS⟩ := bounded_output_projection F hr hrm hdim
    exact hAPS.mpr (h A (fun a => (hA a).trans hD) hDim)
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma bounded_rational_projection_reduction_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ r : ℕ,0 < r → r < C.outputs.length →
        RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
          ((r : ℕ∞) : WithBot ℕ∞) →
        let restricted : (Fin n × Fin (r+1) → ℕ) → ArithmeticCircuit r :=
          fun s => rationalAffineInputCircuit C
            (fun x => (s (x.1,x.2.castSucc) : ℚ)) (fun i => (s (i,Fin.last r) : ℚ))
        PolynomialAPS .rational (circuitPolynomials .rational C) ↔
          ∃ s : Fin n × Fin (r+1) → ℕ,
            (∀ x,s x ≤ r*2^C.gates.length) ∧
            RSCapacity.algDim (imageClosure (rationalComplexPolynomials (restricted s)))=
              ((r : ℕ∞) : WithBot ℕ∞) ∧
            ∀ A : Fin (r+1) × Fin (restricted s).outputs.length → ℕ,
              (∀ x,A x ≤ (r+1)*(2^C.gates.length)^r) →
              RSCapacity.algDim (imageClosure (rationalComplexPolynomials
                (rationalLinearOutputCircuit (restricted s) (fun x => (A x : ℚ)))))=
                  ((r : ℕ∞) : WithBot ℕ∞) →
              L (rationalLinearOutputCircuit (restricted s) (fun x => (A x : ℚ))).encode := by
  obtain ⟨L,hCH,hL⟩ := reduced_rational_aps_in_ch
  refine ⟨L,hCH,?_⟩
  intro n C hValid hNoDiv r hr hrm hDim
  dsimp only
  let F := rationalComplexPolynomials C
  let D := 2^C.gates.length
  have hD : inputDegree F ≤ D := rational_circuit_input_degree_bound C hValid hNoDiv
  apply Iff.trans (rational_polynomial_aps_iff_complex (circuitPolynomials .rational C))
  constructor
  · intro hF
    obtain ⟨s,hs,hClosure⟩ := bounded_direct_affine_section_general F hrm hDim
    let a : Fin n × Fin r → ℚ := fun x => (s (x.1,x.2.castSucc) : ℚ)
    let b : Fin n → ℚ := fun i => (s (i,Fin.last r) : ℚ)
    let R := rationalAffineInputCircuit C a b
    obtain ⟨hR,hRNoDiv,hRCount,hRPolys⟩ := rational_affine_input_circuit_correctness C hValid hNoDiv a b
    obtain ⟨hRAPS,hRDimEq,hRDegree⟩ := rational_affine_input_model C hValid hNoDiv a b
    have hGAPS : hasAPS (composePolynomialMap (parameterMap ((fun i k => a (i,k)),b)) F) := by
      change (0 : Affine ℂ C.outputs.length) ∈ _
      rw [hClosure]
      exact hF
    have hRHasAPS : hasAPS (rationalComplexPolynomials R) := hRAPS.mpr hGAPS
    have hRDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials R))=
        ((r : ℕ∞) : WithBot ℕ∞) := by
      rw [hRDimEq,hClosure]
      exact hDim
    refine ⟨s,(fun x => (hs x).trans (Nat.mul_le_mul_left r hD)),hRDim,?_⟩
    intro A hABound hProjectionDim
    apply (reduced_projection_oracle hL R hr hR hRNoDiv (fun x => (A x : ℚ)) hProjectionDim).mpr
    exact hasAPS_output_projection (rationalComplexPolynomials R)
      (fun x => ((A x : ℚ) : ℂ)) hRHasAPS
  · rintro ⟨s,hs,hRDim,hAll⟩
    let a : Fin n × Fin r → ℚ := fun x => (s (x.1,x.2.castSucc) : ℚ)
    let b : Fin n → ℚ := fun i => (s (i,Fin.last r) : ℚ)
    let R := rationalAffineInputCircuit C a b
    obtain ⟨hR,hRNoDiv,hRCount,hRPolys⟩ := rational_affine_input_circuit_correctness C hValid hNoDiv a b
    obtain ⟨hRAPS,hRDimEq,hRDegree⟩ := rational_affine_input_model C hValid hNoDiv a b
    have hrmR : r < R.outputs.length := by rw [hRCount];exact hrm
    have hCap : (r+1)*(inputDegree (rationalComplexPolynomials R))^r ≤ (r+1)*D^r :=
      Nat.mul_le_mul_left (r+1) (Nat.pow_le_pow_left (hRDegree.trans hD) r)
    have hRHasAPS : hasAPS (rationalComplexPolynomials R) := by
      apply (hasAPS_iff_all_bounded_full_dimension_projections
        (rationalComplexPolynomials R) hr hrmR hRDim ((r+1)*D^r) hCap).mpr
      intro A hABound hProjectionDim
      have hModel := rational_linear_output_model R hR hRNoDiv (fun x => (A x : ℚ))
      have hDimE : RSCapacity.algDim (imageClosure (rationalComplexPolynomials
          (rationalLinearOutputCircuit R (fun x => (A x : ℚ)))))=
            ((r : ℕ∞) : WithBot ℕ∞) := hModel.2.trans hProjectionDim
      have hWord := hAll A hABound hDimE
      exact (reduced_projection_oracle hL R hr hR hRNoDiv (fun x => (A x : ℚ)) hDimE).mp hWord
    exact imageClosure_compose_subset (parameterMap ((fun i k => a (i,k)),b)) F (hRAPS.mp hRHasAPS)
end APSCounting893.Main
end Component_46

open APSCounting893.Main
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        ∀ r : ℕ,0 < r → r < C.outputs.length →
        RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
          ((r : ℕ∞) : WithBot ℕ∞) →
        let restricted : (Fin n × Fin (r+1) → ℕ) → ArithmeticCircuit r :=
          fun s => rationalAffineInputCircuit C
            (fun x => (s (x.1,x.2.castSucc) : ℚ)) (fun i => (s (i,Fin.last r) : ℚ))
        PolynomialAPS .rational (circuitPolynomials .rational C) ↔
          ∃ s : Fin n × Fin (r+1) → ℕ,
            (∀ x,s x ≤ r*2^C.gates.length) ∧
            RSCapacity.algDim (imageClosure (rationalComplexPolynomials (restricted s)))=
              ((r : ℕ∞) : WithBot ℕ∞) ∧
            ∀ A : Fin (r+1) × Fin (restricted s).outputs.length → ℕ,
              (∀ x,A x ≤ (r+1)*(2^C.gates.length)^r) →
              RSCapacity.algDim (imageClosure (rationalComplexPolynomials
                (rationalLinearOutputCircuit (restricted s) (fun x => (A x : ℚ)))))=
                  ((r : ℕ∞) : WithBot ℕ∞) →
              L (rationalLinearOutputCircuit (restricted s) (fun x => (A x : ℚ))).encode := by
  exact APSCounting893.Main.bounded_rational_projection_reduction_proof
