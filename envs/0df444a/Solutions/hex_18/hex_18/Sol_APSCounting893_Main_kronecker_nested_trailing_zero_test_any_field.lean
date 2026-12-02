-- Prove2me | solution 1 for APSCounting893.Main.kronecker_nested_trailing_zero_test_any_field
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:37:04.5351+00:00
-- url     : https://prove2.me/submissions/61be04d6-6d59-4842-ba41-d560d9775865

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib
import Theorems.hex_87.hex_f2.Thm_APSCounting893_Main_kronecker_nested_trailing_zero_test
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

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


end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma extension_trailingCoefficient_map {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (phi : R →+* S) (hphi : Function.Injective phi)
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    trailingCoefficient v (MvPolynomial.map phi p) =
      MvPolynomial.map phi (trailingCoefficient v p) := by
  classical
  unfold trailingCoefficient
  simp only [MvPolynomial.support_map_of_injective p hphi]
  split_ifs
  · exact coefficientIn_map phi v _ p
  · simp
lemma extension_nestedTrailing_map {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (phi : R →+* S) (hphi : Function.Injective phi)
    (order : List (Fin n)) (p : MvPolynomial (Fin n) R) :
    nestedTrailing order (MvPolynomial.map phi p) =
      MvPolynomial.map phi (nestedTrailing order p) := by
  induction order generalizing p with
  | nil => rfl
  | cons v order ih =>
    change nestedTrailing order (trailingCoefficient v (MvPolynomial.map phi p)) = _
    rw [extension_trailingCoefficient_map phi hphi]
    exact ih _
lemma extension_constant_slice_map {R S : Type} [CommRing R] [CommRing S]
    {s q : ℕ} (phi : R →+* S) (p : MvPolynomial (Fin (s+q)) R) :
    MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0)) (MvPolynomial.map phi p) =
      MvPolynomial.map phi (MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0)) p) := by
  have h : (MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0)) :
      MvPolynomial (Fin (s+q)) S →+* MvPolynomial (Fin s) S).comp (MvPolynomial.map phi) =
      (MvPolynomial.map phi).comp
        (MvPolynomial.eval₂Hom C (Fin.addCases X (fun _ : Fin q => 0))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  exact congrArg (fun f : MvPolynomial (Fin (s+q)) R →+* MvPolynomial (Fin s) S => f p) h

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def kroneckerParameterSpecialization {K : Type} [CommRing K]
    (s k B : ℕ) : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
    (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
lemma kronecker_parameter_specialization_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (s k B : ℕ) (p : MvPolynomial (Fin (s+(k+1))) R) :
    MvPolynomial.map (Polynomial.mapRingHom phi) (kroneckerParameterSpecialization s k B p)=
      kroneckerParameterSpecialization s k B (MvPolynomial.map phi p) := by
  have h : (MvPolynomial.map (Polynomial.mapRingHom phi)).comp (kroneckerParameterSpecialization s k B)=
      (kroneckerParameterSpecialization s k B).comp (MvPolynomial.map phi) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [kroneckerParameterSpecialization]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [kroneckerParameterSpecialization]
  exact congrArg (fun f : MvPolynomial (Fin (s+(k+1))) R →+*
    MvPolynomial (Fin (k+1)) (Polynomial S) => f p) h
lemma origin_evaluation_map_ring {R S : Type} [CommRing R] [CommRing S] (phi : R →+* S)
    {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval (fun _ : Fin n => (0:S)) (MvPolynomial.map phi p)=
      phi (MvPolynomial.eval (fun _ : Fin n => (0:R)) p) := by
  rw [MvPolynomial.eval_map]
  symm
  simpa only [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_id,RingHom.comp_id,map_zero] using
    MvPolynomial.map_eval₂Hom (RingHom.id R) (fun _ : Fin n => 0) phi p
lemma kronecker_nested_trailing_zero_test_any_field_proof
    (K : Type) [Field K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          (kroneckerParameterSpecialization s k B R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by
  let E := AlgebraicClosure K
  let phi : K →+* E := algebraMap K E
  let psi : Polynomial K →+* Polynomial E := Polynomial.mapRingHom phi
  have hPsi : Function.Injective psi := Polynomial.map_injective phi phi.injective
  have hPhi : Function.Injective phi := phi.injective
  have hR' : MvPolynomial.map phi R≠0 := by
    simpa only [map_zero] using (MvPolynomial.map_injective phi hPhi).ne hR
  have hD' : (MvPolynomial.map phi R).totalDegree≤D :=
    (coefficientMap_totalDegree_le phi R).trans hD
  have hTest := kronecker_nested_trailing_zero_test E s k D B (MvPolynomial.map phi R) hR' hD' hB
  change MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial E))
      (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
        (kroneckerParameterSpecialization s k B (MvPolynomial.map phi R)))=0 ↔
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
      (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) (MvPolynomial.map phi R))=0 at hTest
  rw [←kronecker_parameter_specialization_map phi s k B R,
    extension_nestedTrailing_map psi hPsi,origin_evaluation_map_ring,
    extension_nestedTrailing_map phi hPhi,extension_constant_slice_map] at hTest
  have hZeroPsi (a : Polynomial K) : psi a=0 ↔ a=0 := by
    constructor
    · intro h
      exact hPsi (by simpa only [map_zero] using h)
    · rintro rfl
      exact map_zero _
  have hZeroMap (p : MvPolynomial (Fin s) K) : MvPolynomial.map phi p=0 ↔ p=0 := by
    constructor
    · intro h
      exact (MvPolynomial.map_injective phi hPhi) (by simpa only [map_zero] using h)
    · rintro rfl
      exact map_zero _
  rw [hZeroPsi,hZeroMap] at hTest
  exact hTest
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
            (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)) R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by
  exact kronecker_nested_trailing_zero_test_any_field_proof K s k D B R hR hD hB

