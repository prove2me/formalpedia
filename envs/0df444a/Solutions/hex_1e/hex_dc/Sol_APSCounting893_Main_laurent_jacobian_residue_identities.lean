-- Prove2me | solution 1 for APSCounting893.Main.laurent_jacobian_residue_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:46.163746+00:00
-- url     : https://prove2.me/submissions/69bd61ad-79e5-47c2-aa6d-5fb505612500

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobianMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianMultilinear F=laurentJacobian F:=rfl
lemma laurentJacobianResidueMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianResidueMultilinear F=laurentResidue (laurentJacobian F):=rfl
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma sum_negative_coordinate_exponents (n : ℕ) :
    (∑ j : Fin n,-Finsupp.single j (1 : ℤ))=laurentResidueExponent n := by
  classical
  ext j
  simp [laurentResidueExponent_apply,Finsupp.single_apply]
lemma laurent_monomial_jacobian {R : Type} [CommRing R] {n : ℕ}
    (e : Fin n → (Fin n →₀ ℤ)) (a : Fin n → R) :
    laurentJacobian (fun i=>AddMonoidAlgebra.single (e i) (a i))=
      AddMonoidAlgebra.single ((∑ i : Fin n,e i)+laurentResidueExponent n)
        (((Matrix.of (fun i j=>e i j)).det : ℤ) * (∏ i : Fin n,a i)) := by
  classical
  let A:=MultivariateLaurent n R
  let E : Matrix (Fin n) (Fin n) ℤ:=Matrix.of (fun i j=>e i j)
  let M : Matrix (Fin n) (Fin n) A:=(Int.castRingHom A).mapMatrix E
  let F : Fin n → A:=fun i=>AddMonoidAlgebra.single (e i) (a i)
  let Y : Fin n → A:=fun j=>AddMonoidAlgebra.single (-Finsupp.single j (1 : ℤ)) 1
  have hMatrix : Matrix.of (fun i j=>laurentPartial j (F i))=
      Matrix.diagonal F*M*Matrix.diagonal Y := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    change laurentPartial j (AddMonoidAlgebra.single (e i) (a i))=
      AddMonoidAlgebra.single (e i) (a i)*(e i j : A)*
        AddMonoidAlgebra.single (-Finsupp.single j (1 : ℤ)) 1
    rw [laurentPartial_single,AddMonoidAlgebra.intCast_def]
    rw [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single]
    simp only [add_zero,mul_one]
    congr 1
    · abel
    · ring
  change (Matrix.of (fun i j=>laurentPartial j (F i))).det=_
  rw [hMatrix,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show M.det=(E.det : A) from (RingHom.map_det (Int.castRingHom A) E).symm]
  dsimp only [F,Y]
  rw [AddMonoidAlgebra.prod_single,AddMonoidAlgebra.prod_single,
    sum_negative_coordinate_exponents,AddMonoidAlgebra.intCast_def]
  simp only [AddMonoidAlgebra.single_mul_single,Finset.prod_const_one,add_zero,mul_one]
  congr 1
  ring
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma matrix_det_zero_of_column_sums {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) R) (hSum : ∀ j,∑ i : Fin n,M i j=0) : M.det=0 := by
  classical
  have hMul : M.transpose.mulVec (fun _=>1)=0 := by
    funext i
    simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_one,Pi.zero_apply] using hSum i
  simpa only [Matrix.det_transpose] using
    (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hMul
      (i:=⟨0,hn⟩) (by simp))
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_monomial_jacobian_residue_zero {R : Type} [CommRing R] {n : ℕ}
    (hn : 0 < n) (e : Fin n → (Fin n →₀ ℤ)) (a : Fin n → R) :
    laurentResidue (laurentJacobian (fun i=>AddMonoidAlgebra.single (e i) (a i)))=0 := by
  classical
  rw [laurent_monomial_jacobian,laurentResidue_single]
  by_cases hSum : (∑ i : Fin n,e i)=0
  · have hDet : (Matrix.of (fun i j=>e i j)).det=0 := by
      apply matrix_det_zero_of_column_sums hn
      intro j
      have hh:=congrArg (fun d : Fin n →₀ ℤ=>d j) hSum
      simpa using hh
    simp [hSum,hDet]
  · have hNe : (∑ i : Fin n,e i)+laurentResidueExponent n≠laurentResidueExponent n :=
      fun hh=>hSum (add_right_cancel (hh.trans (zero_add _).symm))
    simp [hNe]
lemma laurent_jacobian_residue_zero {R : Type} [CommRing R] {n : ℕ}
    (hn : 0 < n) (F : Fin n → MultivariateLaurent n R) :
    laurentResidue (laurentJacobian F)=0 := by
  classical
  have hZero : (laurentJacobianResidueMultilinear :
      MultilinearMap R (fun _ : Fin n=>MultivariateLaurent n R) R)=0 := by
    apply Module.Basis.ext_multilinear
      (fun _=>AddMonoidAlgebra.basis (Fin n →₀ ℤ) R)
    intro e
    change laurentResidue (laurentJacobian (fun i=>AddMonoidAlgebra.single (e i) 1))=0
    exact laurent_monomial_jacobian_residue_zero hn e (fun _=>1)
  exact congrArg (fun f : MultilinearMap R (fun _ : Fin n=>MultivariateLaurent n R) R=>f F) hZero
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_jacobian_residue_identities_proof {R : Type} [CommRing R] {n : ℕ} :
    (∀ (e : Fin n → (Fin n →₀ ℤ)) (a : Fin n → R),
      laurentJacobian (fun i=>AddMonoidAlgebra.single (e i) (a i))=
        AddMonoidAlgebra.single ((∑ i : Fin n,e i)+laurentResidueExponent n)
          (((Matrix.of (fun i j=>e i j)).det : ℤ)*(∏ i : Fin n,a i))) ∧
      (0 < n → ∀ F : Fin n → MultivariateLaurent n R,laurentResidue (laurentJacobian F)=0) := by
  constructor
  · exact laurent_monomial_jacobian
  · exact laurent_jacobian_residue_zero
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] {n : ℕ} :
    (∀ (e : Fin n → (Fin n →₀ ℤ)) (a : Fin n → R),
      laurentJacobian (fun i=>AddMonoidAlgebra.single (e i) (a i))=
        AddMonoidAlgebra.single ((∑ i : Fin n,e i)+laurentResidueExponent n)
          (((Matrix.of (fun i j=>e i j)).det : ℤ)*(∏ i : Fin n,a i))) ∧
      (0 < n → ∀ F : Fin n → MultivariateLaurent n R,laurentResidue (laurentJacobian F)=0) := by
  exact laurent_jacobian_residue_identities_proof
