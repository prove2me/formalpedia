-- Prove2me | solution 1 for PhaseEncodedQGE.theorem_A_8
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T02:51:40.597952+00:00
-- url     : https://prove2.me/submissions/c8b55879-561f-4d0f-b0af-828aaf0f28c2

import Definitions.hex_38.hex_06.Def_DiazModulus
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit
import Definitions.hex_e4.hex_21.Def_PhaseEncodedQGE_Profile
import Definitions.hex_e5.hex_c7.Def_PhaseEncodedQGE_SortedReadout

set_option autoImplicit false

section HLReplayPacket
open Complex ComplexConjugate

/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-!
# Evaluating symmetric polynomials

## Main declarations

* `pow_smul_sum_map_aroots_aeval_mem_range_algebraMap`: Given `k` a multiple of `p.leadingCoeff` and
  `e ≥ q.natDegree`, `k ^ e • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring.
* `MvPolynomial.symmetricSubalgebra.aevalMultiset` evaluates a symmetric polynomial at the elements
  of a multiset.
* `MvPolynomial.symmetricSubalgebra.sumPolynomial` maps `X` to `∑ i, X i`.

These are used in the proof of Lindemann-Weierstrass.
-/

@[expose] public section

open Finset
open scoped Polynomial

/-! ### Back-ports

Three lemmas used below that are not in this Mathlib revision. -/

@[simp] theorem Multiset.esymm_zero' {R : Type*} [CommSemiring R] (s : Multiset R) :
    s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem Multiset.esymm_of_card_lt {R : Type*} [CommSemiring R] {s : Multiset R} {n : ℕ}
    (h : Multiset.card s < n) : s.esymm n = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty n h]
  simp

theorem Polynomial.scaleRoots_aeval_smul' {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : R[X]) (s : R) (x : A) :
    Polynomial.aeval (s • x) (q.scaleRoots s) = s ^ q.natDegree • Polynomial.aeval x q := by
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.aeval_def, Polynomial.aeval_def, map_pow]
  exact Polynomial.scaleRoots_eval₂_mul _ _ _

variable {σ τ R S A : Type*}

namespace MvPolynomial.symmetricSubalgebra

section CommSemiring

variable [Fintype σ] [Fintype τ] [CommRing R] [CommSemiring S] [Algebra R S]

variable (σ R) in
/-- `aevalMultiset` evaluates a symmetric polynomial at the elements of `s`. -/
noncomputable
def aevalMultiset (m : Multiset S) : symmetricSubalgebra σ R →ₐ[R] S :=
  (aeval (fun i : Fin (Fintype.card σ) ↦ m.esymm (i + 1))).comp
    (esymmAlgEquiv (σ := σ) R rfl).symm

theorem aevalMultiset_apply (m : Multiset S) (p : symmetricSubalgebra σ R) :
    aevalMultiset σ R m p =
      aeval (fun i : Fin _ ↦ m.esymm (i + 1)) ((esymmAlgEquiv σ R rfl).symm p) := rfl

theorem aevalMultiset_esymm (m : Multiset S) (i : Fin (Fintype.card σ)) :
    aevalMultiset σ R m ⟨esymm σ R (i + 1), esymm_isSymmetric σ R _⟩ = m.esymm (i + 1) := by
  simp [aevalMultiset_apply, esymmAlgEquiv_symm_apply]

theorem aevalMultiset_map (f : σ → S) (p : symmetricSubalgebra σ R) :
    aevalMultiset σ R (Finset.univ.val.map f) p = aeval f (p : MvPolynomial σ R) := by
  rw [aevalMultiset_apply]
  conv_rhs =>
    rw [← AlgEquiv.apply_symm_apply (esymmAlgEquiv σ R rfl) p]
  simp_rw [esymmAlgEquiv_apply, esymmAlgHom_apply, ← aeval_esymm_eq_multiset_esymm σ R,
    ← comp_aeval, AlgHom.coe_comp, Function.comp_apply]

theorem aevalMultiset_map_of_card_eq (f : τ → S) (p : symmetricSubalgebra σ R)
    (h : Fintype.card σ = Fintype.card τ) :
    aevalMultiset σ R (Finset.univ.val.map f) p =
      aeval (f ∘ Fintype.equivOfCardEq h) (p : MvPolynomial σ R) := by
  rw [← aevalMultiset_map (f ∘ Fintype.equivOfCardEq h) p,
    ← Multiset.map_map f (Fintype.equivOfCardEq h), Multiset.map_univ_val_equiv]

variable (σ) in
/-- `sumPolynomial σ p` is the map sending `X` to `∑ i, X i`. -/
noncomputable
def sumPolynomial (p : R[X]) : symmetricSubalgebra σ R :=
  ⟨∑ i, Polynomial.aeval (X i) p, fun e ↦ by
    simp_rw [map_sum, rename_eq_aeval, ← Polynomial.aeval_algHom_apply, aeval_X, (· ∘ ·)]
    rw [← Equiv.sum_comp e (fun i ↦ Polynomial.aeval (X i) p)]⟩

theorem coe_sumPolynomial (p : R[X]) :
    (sumPolynomial σ p : MvPolynomial σ R) = ∑ i, Polynomial.aeval (X i) p := rfl

theorem aevalMultiset_sumPolynomial
    {m : Multiset S} {p : R[X]} (hm : Multiset.card m = Fintype.card σ) :
    aevalMultiset σ R m (sumPolynomial σ p) = (m.map (fun x ↦ Polynomial.aeval x p)).sum := by
  classical
  conv_lhs => rw [← Multiset.map_univ_coe m]
  rw [aevalMultiset_map_of_card_eq _ _ (by simpa using hm.symm), coe_sumPolynomial, map_sum]
  simp_rw [← Polynomial.aeval_algHom_apply, aeval_X, (· ∘ ·)]
  rw [Equiv.sum_comp _ (fun x : m.ToType ↦ p.aeval x.fst), Finset.sum_eq_multiset_sum,
    ← Function.comp_def (p.aeval ·) (fun x : m.ToType ↦ x.fst), ← Multiset.map_map,
    Multiset.map_univ_coe]

theorem aevalMultiset_mem (B : Subalgebra R S)
    {m : Multiset S} {p : symmetricSubalgebra σ R}
    (h : ∀ i < Fintype.card σ, m.esymm (i + 1) ∈ B) :
    aevalMultiset σ R m p ∈ B := by
  rw [aevalMultiset_apply, MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun _ _ ↦ B.algebraMap_mem _) fun i ↦ h _ i.2

end CommSemiring

section CommRing

variable [Fintype σ] [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

theorem esymm_map_smul_aroots_mem_range_algebraMap [IsDomain A] {q : S[X]} {r : ℕ}
    (hsplit : (q.map (algebraMap S A)).Splits) :
    ((q.aroots A).map (q.leadingCoeff • ·)).esymm r ∈ Set.range (algebraMap S A) := by
  rw [← Algebra.mem_bot, ← Multiset.pow_smul_esymm]
  obtain rfl | hr0 := eq_or_ne r 0
  · simp
  obtain hr | hr := lt_or_ge q.natDegree r
  · simp [Multiset.esymm_of_card_lt ((Polynomial.card_roots_map_le_natDegree _).trans_lt hr)]
  obtain hlc | hlc := eq_or_ne (algebraMap S A q.leadingCoeff) 0
  · simp [Algebra.smul_def, map_pow, hlc, zero_pow hr0]
  have : q.leadingCoeff ^ r • (q.aroots A).esymm r =
      q.leadingCoeff ^ (r - 1) • ((-1) ^ r * (q.map (algebraMap S A)).coeff (q.natDegree - r)) := by
    have : (-1) ^ r * (q.map (algebraMap S A)).coeff (q.natDegree - r) =
        (q.map (algebraMap S A)).leadingCoeff * (q.aroots A).esymm r := by
      rw [Polynomial.coeff_eq_esymm_roots_of_card hsplit.natDegree_eq_card_roots.symm,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc,
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc,
        tsub_tsub_cancel_of_le hr,
        ← mul_assoc, mul_left_comm, ← mul_pow, ← pow_two, neg_one_sq, one_pow, mul_one]
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc]
      exact Nat.sub_le _ _
    rw [this, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc,
      ← Algebra.smul_def, smul_smul, pow_sub_one_mul hr0]
  rw [this]
  exact SMulMemClass.smul_mem _ (mul_mem (pow_mem (by simp) _) (by simp))

theorem aevalMultiset_map_aroots_mem_range_algebraMap [IsDomain A]
    {q : S[X]} {p : symmetricSubalgebra σ R}
    (hsplit : (q.map (algebraMap S A)).Splits) :
    aevalMultiset σ R ((q.aroots A).map (q.leadingCoeff • ·)) p ∈ Set.range (algebraMap S A) :=
  aevalMultiset_mem (IsScalarTower.toAlgHom R S A).range
    fun _ _ ↦ esymm_map_smul_aroots_mem_range_algebraMap hsplit

end CommRing

end MvPolynomial.symmetricSubalgebra

namespace Polynomial

open MvPolynomial.symmetricSubalgebra

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] (p : R[X]) (q : R[X])

/-- `p.leadingCoeff ^ q.natDegree • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring. -/
theorem leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (hsplit : (p.map (algebraMap R A)).Splits) :
    p.leadingCoeff ^ q.natDegree • ((p.aroots A).map (q.aeval ·)).sum ∈
      Set.range (algebraMap R A) := by
  have : (fun x : A ↦ p.leadingCoeff ^ q.natDegree • q.aeval x) =
      ((q.scaleRoots p.leadingCoeff).aeval ·) ∘ (p.leadingCoeff • ·) :=
    _root_.funext fun x ↦ (scaleRoots_aeval_smul' _ _ _).symm
  rw [Multiset.smul_sum, Multiset.map_map, Function.comp_def, this,
    ← Multiset.map_map _ fun x => p.leadingCoeff • x]
  rw [← aevalMultiset_sumPolynomial (σ := Fin (p.aroots A).card) (by simp)]
  exact aevalMultiset_map_aroots_mem_range_algebraMap hsplit

/-- Given `k` a multiple of `p.leadingCoeff` and `e ≥ q.natDegree`,
`k ^ e • ∑ i ∈ p.aroots A, q.aeval i` lies in the base ring. -/
theorem pow_smul_sum_map_aroots_aeval_mem_range_algebraMap
    (k : R) (e : ℕ) (hk : p.leadingCoeff ∣ k) (he : q.natDegree ≤ e)
    (hsplit : (p.map (algebraMap R A)).Splits) :
    k ^ e • ((p.aroots A).map (q.aeval ·)).sum ∈ Set.range (algebraMap R A) := by
  obtain ⟨k, rfl⟩ := hk; obtain ⟨e, rfl⟩ := le_iff_exists_add.mp he
  have : (p.leadingCoeff * k) ^ (q.natDegree + e) =
      (p.leadingCoeff * k) ^ e * k ^ q.natDegree * p.leadingCoeff ^ q.natDegree := by
    ring
  rw [this, mul_smul, ← Algebra.mem_bot]
  apply SMulMemClass.smul_mem
  rw [Algebra.mem_bot]
  exact leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap _ _ hsplit

end Polynomial
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-!
# The Lindemann-Weierstrass theorem

## References

* [Jacobson, *Basic Algebra I, 4.12*][jacobson1974]
-/

noncomputable section

/-! ### Back-port of `Mathlib.Data.Finsupp.Quotient`, absent from this revision. -/

namespace Quot

variable {α β : Type*} {r : α → α → Prop} [Zero β] (f : α →₀ β) (h : ∀ a b, r a b → f a = f b)

/-- Lift a function `α →₀ β` to `Quot r →₀ β`. -/
protected def liftFinsupp : Quot r →₀ β := by
  classical
  refine ⟨Finset.image (mk r) f.support, Quot.lift f h, fun a => ⟨?_, ?_⟩⟩
  · rw [Finset.mem_image]; rintro ⟨b, hb, rfl⟩; exact Finsupp.mem_support_iff.mp hb
  · induction a using Quot.ind
    rw [lift_mk _ h]
    exact fun hb => Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hb)

@[simp]
theorem liftFinsupp_mk (a : α) : Quot.liftFinsupp f h (Quot.mk r a) = f a :=
  rfl

end Quot

namespace Quotient

variable {α β : Type*} {s : Setoid α} [Zero β] (f : α →₀ β) (h : ∀ a b, s a b → f a = f b)

/-- Lift a function `α →₀ β` to `Quotient s →₀ β`. -/
protected def liftFinsupp : Quotient s →₀ β :=
  Quot.liftFinsupp f h

@[simp]
theorem liftFinsupp_mk (a : α) : Quotient.liftFinsupp f h ⟦a⟧ = f a :=
  rfl

end Quotient

namespace LindemannWeierstrass

open scoped AddMonoidAlgebra

open Finset

section mapDomainFixed

variable {F R K : Type*} [Field F] [CommSemiring R] [Algebra F R] [Field K] [Algebra F K]

variable (F R K) in
/-- The subalgebra of the `x : R[X]` fixed by `AddMonoidAlgebra.domCongrAut f` for all `f`. -/
def mapDomainFixed : Subalgebra R R[K] where
  carrier := {x | ∀ f : Gal(K/F), x.domCongr F R f = x}
  mul_mem' {a b} ha hb f := by rw [map_mul, ha, hb]
  add_mem' {a b} ha hb f := by rw [map_add, ha, hb]
  algebraMap_mem' r f := by simp

theorem mem_mapDomainFixed_iff {x : R[K]} :
    x ∈ mapDomainFixed F R K ↔ ∀ i j, i ∈ MulAction.orbit Gal(K/F) j → x.coeff i = x.coeff j := by
  simp? [MulAction.mem_orbit_iff, mapDomainFixed] says
    simp only [mapDomainFixed, MulAction.mem_orbit_iff, AlgEquiv.smul_def, forall_exists_index]
  refine ⟨fun h i j f hi => ?_, fun h f => ?_⟩
  · simp [← hi, ← congr($(h f).coeff (f j))]
  · ext i
    rw [AddMonoidAlgebra.coeff_domCongr]
    exact (h i (f.symm i) f (by simp)).symm

variable (F R K) in
/-- The equivalence between `mapDomainFixed F R K` and the `f : R[X]` with
`Setoid.ker f ≥ MulAction.orbitRel Gal(K/F) K`. -/
def mapDomainFixedEquivSubtype :
    mapDomainFixed F R K ≃ { f : R[K] // MulAction.orbitRel Gal(K/F) K ≤ Setoid.ker f.coeff } :=
  Equiv.subtypeEquivProp <| funext fun _ ↦ propext mem_mapDomainFixed_iff

namespace mapDomainFixed
variable [FiniteDimensional F K] [Normal F K]

open Classical in
/-- The element of `mapDomainFixed F R K` given by `a` on `x` and `0` elsewhere. -/
def single (x : ConjRootClass F K) (a : R) :
    mapDomainFixed F R K :=
  ⟨.ofCoeff <| Finsupp.indicator x.carrier.toFinset fun _ _ => a, by
    rw [mem_mapDomainFixed_iff]
    rintro i j h
    simp_rw [Finsupp.indicator_apply, Set.mem_toFinset, dite_eq_ite]
    congr 1
    simp_rw [ConjRootClass.mem_carrier, eq_iff_iff]
    apply Eq.congr_left
    rwa [ConjRootClass.mk_eq_mk, isConjRoot_iff_exists_algEquiv]⟩

theorem coeff_single_mul_single_zero_ne_zero_iff [CharZero F] [NoZeroDivisors R]
    (x : ConjRootClass F K) {a : R} (ha : a ≠ 0) (y : ConjRootClass F K) {b : R} (hb : b ≠ 0) :
    (mapDomainFixed.single x a * mapDomainFixed.single y b).val.coeff 0 ≠ 0 ↔ x = -y := by
  classical
  simp_rw [mapDomainFixed.single, MulMemClass.mk_mul_mk]
  have : IsAddTorsionFree R := .of_isTorsionFree F R
  simp_rw [Finsupp.indicator_eq_sum_single, AddMonoidAlgebra.ofCoeff_sum,
    sum_mul, mul_sum, AddMonoidAlgebra.ofCoeff_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ← sum_product',
    sum_ite, sum_const_zero, add_zero, sum_const, smul_ne_zero_iff, mul_ne_zero_iff,
    iff_true_intro ha, iff_true_intro hb, and_true, Ne, card_eq_zero, filter_eq_empty_iff,
    not_forall, not_not, exists_prop', nonempty_prop, Prod.exists, mem_product, Set.mem_toFinset]
  convert ConjRootClass.exists_mem_carrier_add_eq_zero x y
  tauto

theorem coeff_single_mul_single_zero_eq_zero_iff [CharZero F] [NoZeroDivisors R]
    (x : ConjRootClass F K) {a : R} (ha : a ≠ 0) (y : ConjRootClass F K) {b : R} (hb : b ≠ 0) :
    (mapDomainFixed.single x a * mapDomainFixed.single y b).val.coeff 0 = 0 ↔ x ≠ -y :=
  (coeff_single_mul_single_zero_ne_zero_iff x ha y hb).not_right

/-- Auxiliary definition for `mapDomainFixed.toFinsupp`. -/
def toFinsuppAux : mapDomainFixed F R K ≃ (ConjRootClass F K →₀ R) := by
  classical
  refine (mapDomainFixedEquivSubtype F R K).trans
    { toFun f :=
        Quot.liftFinsupp (r := IsConjRoot _) f.val.coeff (by
          simp_rw [isConjRoot_iff_exists_algEquiv]
          exact f.2)
      invFun f := ⟨.ofCoeff ⟨f.support.biUnion fun i => i.carrier.toFinset,
        fun x => f (ConjRootClass.mk F x), fun i => ?_⟩, fun i j h ↦ ?_⟩
      left_inv _ := Subtype.ext <| AddMonoidAlgebra.ext <| Finsupp.ext fun x => rfl
      right_inv _ := Finsupp.ext fun x => Quot.inductionOn x fun i => rfl }
  · simp_rw [mem_biUnion, Set.mem_toFinset, ConjRootClass.mem_carrier, Finsupp.mem_support_iff,
      exists_eq_right']
  · rw [Setoid.ker_def, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.coe_mk]
    exact congr_arg f (Quotient.sound (isConjRoot_iff_exists_algEquiv.mpr h))

@[simp]
private theorem toFinsuppAux_apply_apply_mk (f : mapDomainFixed F R K) (i : K) :
    toFinsuppAux f (ConjRootClass.mk F i) = f.val.coeff i :=
  rfl

/-- `mapDomainFixed F R K` is isomorphic to the finitely supported functions from
`ConjRootClass F K` into `R`. -/
def toFinsupp : mapDomainFixed F R K ≃ₗ[R] ConjRootClass F K →₀ R where
  toEquiv := toFinsuppAux
  map_add' x y := by
    ext i
    induction i
    simp_rw [Finsupp.coe_add, Pi.add_apply, Equiv.toFun_as_coe, toFinsuppAux_apply_apply_mk,
      AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' r x := by
    ext i
    induction i
    simp_rw [Finsupp.coe_smul, Equiv.toFun_as_coe, toFinsuppAux_apply_apply_mk, SetLike.val_smul,
      RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Pi.smul_apply, toFinsuppAux_apply_apply_mk,
      Finsupp.smul_apply]

@[simp]
theorem toFinsupp_apply_zero (f : mapDomainFixed F R K) :
    toFinsupp f 0 = f.val.coeff 0 :=
  rfl

theorem toFinsupp_apply_mk (f : mapDomainFixed F R K) (i : K) :
    toFinsupp f (ConjRootClass.mk F i) = f.val.coeff i :=
  rfl

theorem toFinsupp_single (x : ConjRootClass F K) (a : R) :
    toFinsupp (mapDomainFixed.single x a) = Finsupp.single x a := by
  classical
  ext i; induction i with | h i => ?_
  rw [toFinsupp_apply_mk]
  simp only [single]
  rw [Finsupp.single_apply, Finsupp.indicator_apply, dite_eq_ite]
  congr 1
  rw [Set.mem_toFinset, ConjRootClass.mem_carrier, eq_comm (a := x)]

theorem toFinsupp_sum_single (x : mapDomainFixed F R K) :
    (toFinsupp x).sum (mapDomainFixed.single (F := F) (K := K)) = x := by
  simp_rw [← toFinsupp.injective.eq_iff, map_finsuppSum, toFinsupp_single, Finsupp.sum_single]

open Classical in
theorem lift_eq_sum_toFinsupp (A : Type*) [Semiring A] [Algebra R A]
    (φ : Multiplicative K →* A) (x : mapDomainFixed F R K) :
    AddMonoidAlgebra.lift R A K φ x =
      (toFinsupp x).sum fun c xc ↦ xc • ∑ a ∈ c.carrier, φ (.ofAdd a) := by
  conv_lhs => rw [← mapDomainFixed.toFinsupp_sum_single x]
  have (s' : Finset K) (b : R) :
      ((Finsupp.indicator s' fun _ _ => b).sum fun a c => c • φ (.ofAdd a)) =
        ∑ a ∈ s', b • φ (.ofAdd a) :=
    Finsupp.sum_indicator_index _ fun i _ => by rw [zero_smul]
  conv_lhs => rw [Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
  simp_rw [map_sum, AddMonoidAlgebra.lift_apply]
  change (∑ i ∈ (toFinsupp x).support, Finsupp.sum (AddMonoidAlgebra.coeff _) _) = _
  simp_rw [mapDomainFixed.single, this, smul_sum, Finsupp.sum]

end mapDomainFixed

end mapDomainFixed

open Complex

theorem descend_coeff (F : Type*) {K G S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [AddCommMonoid G] [Semiring S] [NoZeroDivisors K[G]]
    (f : K[G] →+* S)
    (x : K[G]) (x0 : x ≠ 0) (hfx : f x = 0) :
    ∃ (y : F[G]), y ≠ 0 ∧ f (y.mapRingHom _ (algebraMap F K)) = 0 := by
  classical
  let y := ∏ f : Gal(K/F), x.mapAlgAut _ _ f
  have hy : ∀ f : Gal(K/F), y.mapAlgAut _ _ f = y := by
    intro f; dsimp only [y]
    simp_rw [map_prod, ← AlgEquiv.trans_apply, ← AlgEquiv.aut_mul, ← map_mul]
    exact (Group.mulLeft_bijective f).prod_comp fun g => x.mapAlgAut _ _ g
  have y0 : y ≠ 0 := by
    dsimp only [y]; rw [prod_ne_zero_iff]; intro f _hf
    rwa [map_ne_zero_iff]
    apply EquivLike.injective
  have hfy : f y = 0 := by
    suffices
      f (x.mapAlgAut _ _ 1 * ∏ f ∈ univ.erase 1, x.mapAlgAut _ _ f) = 0 by
      convert this
      exact (mul_prod_erase (univ : Finset Gal(K/F)) _ (mem_univ _)).symm
    simp [map_one, hfx]
  clear_value y
  have y_mem : ∀ i : G, y.coeff i ∈ Set.range (algebraMap F K) := by
    intro i
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro f
    simpa using congr($(hy f).coeff i)
  obtain ⟨y, rfl⟩ : y ∈ Set.range (AddMonoidAlgebra.mapRingHom _ (algebraMap F K)) := by
    rwa [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.range_map]
  refine ⟨y, (map_ne_zero_iff _ ?_).mp y0, hfy⟩
  simpa [AddMonoidAlgebra.coe_mapRingHom] using
    AddMonoidAlgebra.map_injective _ (algebraMap F K).injective

theorem exists_mapDomainFixed {F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [NoZeroDivisors F[K]] [Semiring S] [Algebra F S]
    (f : F[K] →ₐ[F] S)
    (x : F[K]) (x0 : x ≠ 0) (hfx : f x = 0) :
    ∃ (y : mapDomainFixed F F K), y ≠ 0 ∧ f y = 0 := by
  classical
  refine ⟨⟨∏ f : Gal(K/F), x.domCongr F _ (f : K ≃+ K), ?_⟩,
    fun h => absurd (Subtype.mk.inj h) ?_, ?_⟩
  · intro f
    rw [map_prod]
    simp_rw [← AlgEquiv.trans_apply, AddMonoidAlgebra.trans_domCongr_domCongr]
    exact (Group.mulLeft_bijective f).prod_comp fun g ↦ x.domCongrAut F _ (g : K ≃+ K)
  · simpa [prod_eq_zero_iff]
  · dsimp only
    rw [← mul_prod_erase univ _ (mem_univ .refl),
      show ((.refl : Gal(K/F)) : K ≃+ K) = .refl _ from rfl, AddMonoidAlgebra.domCongr_refl,
      AlgEquiv.coe_refl, id_def, map_mul, hfx, zero_mul]

open Classical in
theorem exists_conjRootClass_sum {F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Normal F K] [CharZero F]
    [Semiring S] [Algebra F S]
    (φ : Multiplicative K →* S)
    (x : mapDomainFixed F F K) (x0 : x ≠ 0) (hx : AddMonoidAlgebra.lift F _ _ φ x = 0) :
    ∃ (w : F) (_w0 : w ≠ 0) (w' : ConjRootClass F K →₀ F) (_hw' : w' 0 = 0),
      (algebraMap F S w + w'.sum fun c wc ↦ wc • ∑ x ∈ c.carrier, φ (.ofAdd x)) = 0 := by
  rw [← (mapDomainFixed.toFinsupp.injective).ne_iff, map_zero] at x0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr x0
  set x' := x * mapDomainFixed.single (-i) (1 : F) with x'_def
  have hx' : mapDomainFixed.toFinsupp x' 0 ≠ 0 := by
    rw [x'_def, ← mapDomainFixed.toFinsupp_sum_single x,
      Finsupp.sum, ← add_sum_erase _ _ hi, add_mul, sum_mul, map_add,
      Finsupp.add_apply, mapDomainFixed.toFinsupp_apply_zero, mapDomainFixed.toFinsupp_apply_zero]
    convert_to ((mapDomainFixed.single i (mapDomainFixed.toFinsupp x i) *
      mapDomainFixed.single (-i) 1).val.coeff 0 + 0 : F) ≠ 0
    · congr 1
      rw [AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_erase, Finsupp.mem_support_iff] at hj
      rw [mapDomainFixed.coeff_single_mul_single_zero_eq_zero_iff _ hj.2]
      · rw [neg_neg]; exact hj.1
      · exact one_ne_zero
    rw [add_zero, mapDomainFixed.coeff_single_mul_single_zero_ne_zero_iff]
    · rw [neg_neg]
    · rwa [Finsupp.mem_support_iff] at hi
    · exact one_ne_zero
  have zero_mem : (0 : ConjRootClass F K) ∈ (mapDomainFixed.toFinsupp x').support := by
    rwa [Finsupp.mem_support_iff]
  have lift_x' : AddMonoidAlgebra.lift F _ _ φ x' = 0 := by
    dsimp only [x']
    rw [Subalgebra.coe_mul, map_mul, hx, zero_mul]
  use mapDomainFixed.toFinsupp x' 0, hx', (mapDomainFixed.toFinsupp x').erase 0, Finsupp.erase_same
  rw [← lift_x', mapDomainFixed.lift_eq_sum_toFinsupp, ← Finsupp.add_sum_erase _ _ _ zero_mem]
  simp_rw [ConjRootClass.carrier_zero, Set.toFinset_singleton, sum_singleton, ofAdd_zero, map_one,
    Algebra.algebraMap_eq_smul_one]

variable {ι : Type*} [Fintype ι]

theorem exists_addMonoidAlgebra {K S : Type*}
    [Field K] [Semiring S] [Algebra K S]
    (φ : Multiplicative K →* S)
    (u' : ι → K) (u'_inj : Function.Injective u')
    (v' : ι → K) (v0 : v' ≠ 0)
    (h : ∑ i : ι, algebraMap K S (v' i) * φ (.ofAdd (u' i)) = 0) :
    ∃ (f : K[K]), f ≠ 0 ∧ AddMonoidAlgebra.lift _ _ _ φ f = 0 := by
  classical
  let f : K[K] := (AddMonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm v').mapDomain u'
  refine ⟨f, ?_, ?_⟩
  · simp_rw [Ne, funext_iff, Pi.zero_apply] at v0; push Not at v0
    obtain ⟨i, hv'i⟩ := v0
    have h : f.coeff (u' i) ≠ 0 := by
      unfold f
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
        Finsupp.mapDomain_apply u'_inj]
      simpa
    clear_value f
    rintro rfl
    simp at h
  · rw [AddMonoidAlgebra.lift_apply, ← h, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.sum_mapDomain_index_inj u'_inj]
    simp [Finsupp.sum_fintype, Algebra.smul_def]

theorem clear_coefficient_denominator (R : Type*) {F S ι : Type*}
    [CommRing R] [Nontrivial R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Semiring S] [Algebra R S] [Algebra F S] [IsScalarTower R F S]
    (f : ι → S)
    (w : F) (w0 : w ≠ 0) (w' : ι →₀ F)
    (h : (algebraMap F S w + w'.sum fun c wc ↦ wc • f c) = 0) :
    ∃ (w : R) (_w0 : w ≠ 0) (w'' : ι →₀ R), w''.support ⊆ w'.support ∧
      (algebraMap R S w + w''.sum fun c wc ↦ wc • f c) = 0 := by
  classical
  obtain ⟨⟨N, N0⟩, hN⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) ({w} ∪ w'.frange)
  replace N0 := nonZeroDivisors.ne_zero N0
  simp only [mem_union, mem_singleton, IsLocalization.IsInteger, RingHom.mem_rangeS,
    forall_eq_or_imp] at hN
  choose x hx using hN.1
  choose x' hx' using hN.2
  set w'' := Finsupp.indicator w'.support
    (fun i hi ↦ x' (w' i) (by simpa [Finsupp.mem_frange] using hi)) with w''_def
  have hw'' : ∀ i, algebraMap R F (w'' i) = N • w' i := by
    simp only [w'', Finsupp.indicator_apply, Finsupp.mem_support_iff, ne_eq]
    intro i
    split_ifs with h0 <;> simp [h0, hx']
  have : IsCancelMulZero R := .of_faithfulSMul R F
  have x0 : x ≠ 0 := by
    rintro ⟨rfl⟩
    simp [eq_comm, N0, w0] at hx
  use x, x0, w'', Finsupp.support_indicator_subset _ _
  rw [Finsupp.sum] at h
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (by simp), ← w''_def]
  simp_rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R F S, hx, hw'', Algebra.smul_def,
    map_mul, mul_assoc, ← mul_sum, ← mul_add, ← Algebra.smul_def, h, smul_zero]

open Polynomial

open Classical in
theorem sum_conjRootClass_eq_sum_map_aroots {R F K S : Type*}
    [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Normal F K] [CharZero F]
    [Field S] [Algebra K S] [Algebra F S] [IsScalarTower F K S]
    [CommSemiring R] [Algebra R S]
    (φ : Multiplicative S →* S) (w' : ConjRootClass F K →₀ R) (hw' : w' 0 = 0) :
    ∃ (w'' : F[X] →₀ R), (∀ p ∈ w''.support, p.eval 0 ≠ 0) ∧
      (w'.sum fun c wc ↦ wc • ∑ x ∈ c.carrier,
          φ.comp (algebraMap K S).toAddMonoidHom.toMultiplicative (.ofAdd x)) =
        w''.sum (fun p c ↦ c • ((p.aroots S).map fun x => φ (.ofAdd x)).sum) := by
  refine ⟨w'.mapDomain ConjRootClass.minpoly, ?_, ?_⟩
  · intro p hp
    classical
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    suffices (c.minpoly.map (algebraMap F K)).eval (algebraMap F K 0) ≠ 0 by
      rwa [eval_map_algebraMap, aeval_algebraMap_apply, _root_.map_ne_zero] at this
    rw [RingHom.map_zero, ConjRootClass.minpoly.map_eq_prod, eval_prod, prod_ne_zero_iff]
    intro a ha
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    rw [Set.mem_toFinset, ConjRootClass.mem_carrier, ConjRootClass.mk_zero] at ha
    subst ha
    simp [hw'] at hc
  · rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    refine sum_congr rfl fun c _hc => ?_
    dsimp
    rw [← c.splits_minpoly.map_aroots_algebraMap, c.aroots_minpoly_eq_carrier_val]
    simp

theorem clear_polynomial_denominator (R : Type*) {F S : Type*}
    [CommRing R] [Nontrivial R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra F S] [IsScalarTower R F S]
    (f : S → S)
    (w : ℤ) (w' : F[X] →₀ ℤ) (hw' : ∀ p ∈ w'.support, p.eval 0 ≠ 0)
    (h : w + w'.sum (fun p c ↦ c • ((p.aroots S).map f).sum) = 0) :
    ∃ (w' : R[X] →₀ ℤ), (∀ p ∈ w'.support, p.eval 0 ≠ 0) ∧
      w + w'.sum (fun p c ↦ c • ((p.aroots S).map f).sum) = 0 := by
  choose b hb hbp using IsLocalization.integerNormalization_spec (nonZeroDivisors R) (S := F)
  refine ⟨w'.mapDomain (IsLocalization.integerNormalization (nonZeroDivisors R)), ?_, ?_⟩
  · intro p hp
    suffices aeval (algebraMap R F 0) p ≠ 0 by
      rwa [aeval_algebraMap_apply, map_ne_zero_iff _ (IsFractionRing.injective R F)] at this
    classical
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    have : IsCancelMulZero R := .of_faithfulSMul R F
    rw [map_zero, ← eval_map_algebraMap, hbp, eval_smul, smul_ne_zero_iff]
    exact ⟨nonZeroDivisors.ne_zero (hb _), hw' q hq⟩
  · rw [← h, add_right_inj, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    congr!
    change roots _ = roots _
    rw [IsScalarTower.algebraMap_eq R F S, ← Polynomial.map_map, hbp,
      Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.map_mul, map_C, roots_C_mul]
    rw [map_ne_zero_iff _ (algebraMap F S).injective,
      map_ne_zero_iff _ (IsFractionRing.injective R F)]
    exact nonZeroDivisors.ne_zero (hb _)

theorem exists_sum_map_aroots {S : Type*}
    [Field S] [Algebra ℚ S] [IsAlgClosed S]
    (φ : Multiplicative S →* S)
    (u : ι → S) (hu : ∀ i, IsIntegral ℚ (u i))
    (u_inj : Function.Injective u) (v : ι → S) (hv : ∀ i, IsIntegral ℚ (v i)) (v0 : v ≠ 0)
    (h : ∑ i, v i * φ (.ofAdd <| u i) = 0) :
    ∃ (w : ℤ), w ≠ 0 ∧ ∃ (w' : ℤ[X] →₀ ℤ), (∀ p ∈ w'.support, p.eval 0 ≠ 0) ∧
      w + w'.sum (fun p c ↦ c • ((p.aroots S).map (φ <| .ofAdd ·)).sum) = 0 := by
  classical
  let s := univ.image u ∪ univ.image v
  have hs : ∀ x ∈ s, IsIntegral ℚ x := by simp [s, or_imp, forall_and, hu, hv]
  let poly : ℚ[X] := ∏ x ∈ s, minpoly ℚ x
  let K : IntermediateField ℚ S := IntermediateField.adjoin ℚ (poly.rootSet S)
  let _i : Algebra ℚ K := K.algebra'
  let _ : Algebra K S := K.val.toRingHom.toAlgebra
  have _ : IsSplittingField ℚ K poly :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K poly
  have : Normal ℚ K := .of_isSplittingField poly
  have : IsGalois ℚ K := ⟨⟩
  have algebraMap_K_apply x : algebraMap K S x = x := rfl
  have mem_K {x : S} (hx : x ∈ s) : x ∈ K := by
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet, map_prod, prod_eq_zero_iff]
    exact ⟨prod_ne_zero_iff.mpr fun x hx => minpoly.ne_zero (hs x hx), x, hx, minpoly.aeval _ _⟩
  have u_mem (i) : u i ∈ K := mem_K (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have v_mem (i) : v i ∈ K := mem_K (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  let u' : ι → K := fun i : ι => ⟨u i, u_mem i⟩
  let v' : ι → K := fun i : ι => ⟨v i, v_mem i⟩
  obtain ⟨f, f0, hf⟩ : ∃ (f : K[K]), f ≠ 0 ∧
    AddMonoidAlgebra.lift _ _ _
      (φ.comp (algebraMap K S).toAddMonoidHom.toMultiplicative) f = 0 := by
    refine exists_addMonoidAlgebra _ u' ?_ v' ?_ ?_
    · exact fun i j hij ↦ u_inj (Subtype.mk.inj hij)
    · simp_rw [Ne, funext_iff, Pi.zero_apply] at v0 ⊢; push Not at v0 ⊢
      exact v0.imp fun i hvi ↦ by rwa [Ne, ← ZeroMemClass.coe_eq_zero]
    · simpa [algebraMap_K_apply, u', v']
  obtain ⟨f, f0, hf⟩ := descend_coeff ℚ _ f f0 hf
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_mapRingHom_algebraMap] at hf
  obtain ⟨f, f0, hf⟩ := exists_mapDomainFixed _ f f0 hf
  obtain ⟨w, w0, w', hw', h⟩ := exists_conjRootClass_sum _ f f0 hf
  obtain ⟨w', hw', h'⟩ := sum_conjRootClass_eq_sum_map_aroots φ w' hw'
  obtain ⟨w, w0, w', hw'', h⟩ := clear_coefficient_denominator ℤ _ w w0 w' (h' ▸ h)
  exact ⟨w, w0, clear_polynomial_denominator ℤ _ w w' (fun p hp ↦ hw' p (hw'' hp)) h⟩

end LindemannWeierstrass
/-
Copyright (c) 2022 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/



/-!
# The Lindemann-Weierstrass theorem

## References

* [Jacobson, *Basic Algebra I, 4.12*][jacobson1974]
-/

@[expose] public section

open scoped Nat

open Complex Finset Polynomial

variable {ι : Type*}

theorem linearIndependent_exp' [Fintype ι] (u : ι → ℂ) (hu : ∀ i, IsIntegral ℚ (u i))
    (u_inj : Function.Injective u) (v : ι → ℂ) (hv : ∀ i, IsIntegral ℚ (v i))
    (h : ∑ i, v i * exp (u i) = 0) : v = 0 := by
  -- Start of proof of theorem 4.22 (Jacobson, p. 281).
  -- Assume v is not identically zero.
  by_contra! v0
  -- This implies we have a similar sum `w + ∑ p, w' p • ∑ u ∈ p.aroots ℂ, exp u = 0` where
  -- `w` and `w' p` are integers, `w ≠ 0`, and the `p` in the support of `w'` are integral
  -- polynomials with nonzero constant coefficients.
  obtain ⟨w, w0, w'', p0, h⟩ :=
    LindemannWeierstrass.exists_sum_map_aroots expMonoidHom u hu u_inj v hv v0 h
  simp_rw [expMonoidHom_apply, toAdd_ofAdd] at h
  let p : w''.support → ℤ[X] := Subtype.val
  let w' := w'' ∘ p
  -- Note that none of the `p j` are zero.
  have p0' : ∀ j, p j ≠ 0 := by intro ⟨_, hp⟩ rfl; simpa using p0 _ hp
  -- And the sum is not trivial. (Otherwise `w = 0`.)
  have I : Nonempty w''.support := by
    rw [Finset.nonempty_coe_sort, Finsupp.support_nonempty_iff]
    rintro rfl; rw [Finsupp.sum_zero_index, add_zero, Int.cast_eq_zero] at h
    exact w0 h
  -- Let `P` be the product of the `p j`, which has a nonzero constant coefficient as well.
  let P := ∏ j, p j
  have P0 : P.eval 0 ≠ 0 := by
    dsimp only [P]; rw [eval_prod, prod_ne_zero_iff]; exact fun ⟨p, hp⟩ _ => p0 p hp
  have P0' : P ≠ 0 := by intro h; simp [h] at P0
  have mem_aroots {j x} (hx : x ∈ (p j).aroots ℂ) : x ∈ P.aroots ℂ := by
    rw [mem_aroots', Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int] at hx ⊢
    rw [map_prod]
    exact ⟨P0', prod_eq_zero (mem_univ _) hx.2⟩
  -- Now let `K` be the splitting field of `P` in ℂ.
  obtain ⟨K, _, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : Algebra K ℂ)
      (_ : IsScalarTower ℚ K ℂ), IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ)) :=
    ⟨IntermediateField.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet ℂ),
      inferInstance, inferInstance, inferInstance, inferInstance,
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)⟩
  have : CharZero K := algebraRat.charZero K
  -- All the `p j` split in `K`.
  have splits_p (j) : ((p j).map (algebraMap ℤ K)).Splits := by
    have P0'' : P.map (algebraMap ℤ K) ≠ 0 := by
      rwa [Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int]
    refine .of_dvd ?_ P0'' ?_
    · rw [IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map]
      exact IsSplittingField.splits _ _
    simp_rw [P, Polynomial.map_prod]
    exact dvd_prod_of_mem _ (mem_univ _)
  -- The roots of `p j` in `ℂ` are simply the roots in `K` embedded into `ℂ`
  have aroots_K_eq_aroots_ℂ (j) (f : ℂ → ℂ) :
      (((p j).aroots K).map fun x => f (algebraMap K ℂ x)) = (((p j).aroots ℂ).map f) := by
    rw [← (splits_p j).map_aroots_algebraMap (B := ℂ), Multiset.map_map, Function.comp_def]
  replace h : ↑w + ∑ j, w' j • (((p j).aroots ℂ).map exp).sum = 0 := by
    rwa [Finsupp.sum, ← Finset.sum_coe_sort] at h
  simp_rw [← aroots_K_eq_aroots_ℂ] at h
  -- The following roughly matches Jacobson, p. 286.
  -- Let `k` be the product of the leading coefficients of the `p j` (i.e., `P.leadingCoeff`).
  let k : ℤ := ∏ j, (p j).leadingCoeff
  have k0 : k ≠ 0 := prod_ne_zero_iff.mpr fun j _hj => leadingCoeff_ne_zero.mpr (p0' j)
  have sz_h (j) : (p j).leadingCoeff ∣ k := dvd_prod_of_mem _ (mem_univ _)
  -- Now there exists a constant `c : ℝ`, such that for each prime `p > |P₀|` we have `nₚ : ℤ` and
  -- `gₚ : ℤ[X]` such that
  -- * `p` does not divide `nₚ`
  -- * `deg(gₚ) ≤ p * deg(f) - 1` (`≤ p * deg(f)` is sufficient)
  -- * all complex roots `r` of `P` satisfy `|nₚ * exp r - p * gₚ(r)| ≤ c ^ p / (p - 1)!`
  obtain ⟨c, hc'⟩ := LindemannWeierstrass.exp_polynomial_approx P P0
  -- Let `L` be a nonnegative upper bound on the norms of the coefficients of the sum.
  let L := sup' univ univ_nonempty fun j => ‖w' j‖
  have L0 : 0 ≤ L := I.elim fun j => (norm_nonneg (w' j)).trans (le_sup' (‖w' ·‖) (mem_univ j))
  -- Now there exists a sufficiently large prime `q` such that
  -- `L * (∑ i, ((p i).aroots ℂ).card) * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1`.
  let N := max (P.eval 0).natAbs (max k.natAbs w.natAbs)
  obtain ⟨q, hqN, prime_q, hq⟩ : ∃ q : ℕ, N < q ∧ Nat.Prime q ∧
      L * (∑ i, ((p i).aroots ℂ).card) * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! < 1 := by
    have (x : ℝ) : Filter.Tendsto (fun n ↦ x ^ n / (n - 1)!) .atTop (nhds 0) := by
      suffices Filter.Tendsto ((fun n ↦ x ^ (n + 1) / n !) ∘ (· - 1)) .atTop (nhds 0) from
        this.congr' <| Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ by simp [h]⟩
      have := (FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul x
      simp_rw [← mul_div_assoc, ← pow_succ', mul_zero] at this
      exact this.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ↦ by omega⟩)
    simpa only [Nat.succ_le_iff, mul_div_assoc] using
      Filter.Frequently.forall_exists_of_atTop
        ((Filter.frequently_atTop.mpr Nat.exists_infinite_primes).and_eventually <|
          Filter.Tendsto.eventually_lt_const (u := 1) (by simp)
            ((this (‖k‖ ^ P.natDegree * c)).const_mul (L * ∑ i, Multiset.card ((p i).aroots ℂ))))
        (N + 1)
  -- And this `q` is in particular large enough to apply `hc'`.
  obtain ⟨n, hn, gp, hgp, hc⟩ := hc' q (by order) prime_q
  replace hgp : gp.natDegree ≤ P.natDegree * q := by rw [mul_comm]; exact hgp.trans tsub_le_self
  clear hc'
  let t := P.natDegree * q
  -- Now `k` is a positive integer such that for every `j`,
  -- `k ^ t * ∑ u ∈ (p j).aroots K, gp u` is an integer.
  -- Let `sz` be the vector such that `sz j` is that corresponding integer.
  choose sz hsz using fun j ↦
    pow_smul_sum_map_aroots_aeval_mem_range_algebraMap (p j) gp k t (sz_h j) hgp (splits_p j)
  replace hsz : k ^ t • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval x).sum =
      algebraMap ℤ K (∑ j, w' j • sz j) := by
    simp_rw [smul_sum, smul_comm (k ^ t), ← hsz, map_sum, map_zsmul]
  -- Then `k ^ t * n * w + q * ∑ j, w' j • sz j
  --  = k ^ t • (∑ j, w' j • ∑ u ∈ (p j).aroots K, q • gp u - n • exp u))`.
  have H' := calc
    ((k ^ t * n * w + q * ∑ j, w' j • sz j : ℤ) : ℂ)
    _ = algebraMap K ℂ (k ^ t • n • (w : K) + q • algebraMap ℤ K (∑ j, w' j • sz j)) := by
      simp [mul_assoc]
    _ = algebraMap K ℂ
          (k ^ t • n • (w : K) +
            q • k ^ t • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval x).sum) := by
      rw [hsz]
    _ = algebraMap K ℂ
          (k ^ t • (n • (w : K) +
            q • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval x).sum)) := by
      simp_rw [smul_add, smul_comm (k ^ t)]
    _ = k ^ t • (n • (w : ℂ) +
          q • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval (algebraMap K ℂ x)).sum) := by
      simp only [map_add, map_nsmul, map_zsmul, map_intCast, map_sum, map_multiset_sum,
        Multiset.map_map, Function.comp, ← aeval_algebraMap_apply]
    _ = k ^ t •
        (q • ∑ j, w' j • (((p j).aroots K).map fun x => gp.aeval (algebraMap K ℂ x)).sum -
          n • ∑ j, w' j • (((p j).aroots K).map fun x => exp (algebraMap K ℂ x)).sum) := by
      rw [← eq_neg_iff_add_eq_zero] at h
      rw [h, smul_neg, neg_add_eq_sub]
    _ = k ^ t •
          (∑ j, w' j • (((p j).aroots K).map fun x => q • gp.aeval (algebraMap K ℂ x)).sum -
            ∑ j, w' j • (((p j).aroots K).map fun x => n • exp (algebraMap K ℂ x)).sum) := by
      simp_rw [smul_sum, Multiset.smul_sum, Multiset.map_map, Function.comp,
        smul_comm n, smul_comm q]
    _ = k ^ t • ∑ j, w' j • (((p j).aroots K).map fun x =>
                        q • gp.aeval (algebraMap K ℂ x) - n • exp (algebraMap K ℂ x)).sum := by
      simp only [← smul_sub, ← sum_sub_distrib, ← Multiset.sum_map_sub]
    _ = k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum := by
      congr!
      exact aroots_K_eq_aroots_ℂ _ (fun x ↦ q • gp.aeval x - n • exp x)
  -- And, as we've taken `q` sufficiently large, `‖k ^ t * n * w + q * ∑ j, w' j • sz j‖ < 1`.
  have H := calc
    ‖((k ^ t * n * w + q * ∑ j, w' j • sz j : ℤ) : ℂ)‖
    _ = ‖k ^ t • ∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      rw [H']
    _ = ‖k ^ t‖ * ‖∑ j, w' j • (((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      rw [norm_smul]
    _ ≤ ‖k ^ t‖ * ∑ j, L * ‖(((p j).aroots ℂ).map fun x => q • gp.aeval x - n • exp x).sum‖ := by
      grw [norm_sum_le]
      simp_rw [norm_smul]
      gcongr
      exact le_sup' (‖w' ·‖) (mem_univ _)
    _ ≤ ‖k ^ t‖ *
        ∑ j, L * (Multiset.map (fun x ↦ ‖q • (aeval x) gp - n • cexp x‖) ((p j).aroots ℂ)).sum := by
      gcongr
      grw [norm_multiset_sum_le]
      rw [Multiset.map_map, Function.comp_def]
    _ ≤ ‖k ^ t‖ * ∑ j, L * (((p j).aroots ℂ).map fun _ => c ^ q / ↑(q - 1)!).sum := by
      gcongr
      refine Multiset.sum_map_le_sum_map _ _ fun x hx => ?_
      rw [norm_sub_rev]
      exact hc (mem_aroots hx)
    _ = L * (∑ i, ((p i).aroots ℂ).card) * (‖k‖ ^ P.natDegree * c) ^ q / (q - 1)! := by
      simp_rw [norm_pow, Multiset.map_const', Multiset.sum_replicate, ← mul_sum, ← sum_smul,
        nsmul_eq_mul]
      ring
    _ < 1 := hq
  -- The left-hand side is an integer with norm less than one, so is zero. Since the second term
  -- is a multiple of `q`, so is the first term.
  rw [norm_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at H
  replace H : q ∣ (k ^ t * n * w).natAbs := by
    rw [← Int.ofNat_dvd_left, ← Int.dvd_add_self_mul, H]
    exact dvd_zero _
  -- But `q` is prime and divides none of the factors, so we have our contradiction.
  simp_rw [Int.natAbs_mul, prime_q.dvd_mul, Int.natAbs_pow] at H
  obtain (H | H) | H := H
  · order [Nat.le_of_dvd (Int.natAbs_pos.mpr k0) <| prime_q.dvd_of_dvd_pow H]
  · rw [← Int.ofNat_dvd_left] at H
    contradiction
  · order [Nat.le_of_dvd (Int.natAbs_pos.mpr w0) H]

theorem linearIndependent_exp (u : ι → integralClosure ℚ ℂ) (u_inj : u.Injective) :
    LinearIndependent (integralClosure ℚ ℂ) fun i ↦ exp (u i) :=
  linearIndependent_iff'.mpr fun s v h ↦ by
    simpa [funext_iff] using linearIndependent_exp' (ι := s) (u ·) (u · |>.2)
      (fun i j ↦ by simpa [Subtype.coe_inj] using @u_inj i j)
      (v ·) (v · |>.2) (by simpa [sum_attach _ fun x ↦ v x * cexp (u x)])

theorem algebraicIndependent_exp (u : ι → integralClosure ℚ ℂ) (hu : LinearIndependent ℕ u) :
    AlgebraicIndependent (integralClosure ℚ ℂ) fun i ↦ exp (u i) := by
  rw [algebraicIndependent_iff]
  intro p hp
  simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Algebra.smul_def, ← exp_nsmul,
    ← exp_sum] at hp
  norm_cast at hp
  apply AddMonoidAlgebra.ext
  apply linearIndependent_iff.mp (linearIndependent_exp (fun e ↦ ∑ i ∈ e.support, e i • u i) _)
  exacts [hp, hu]

theorem transcendental_exp {a : ℂ} (a0 : a ≠ 0) (ha : IsAlgebraic ℤ a) :
    Transcendental ℤ (exp a) := by
  intro h
  have is_integral_a : IsIntegral ℚ a :=
    isAlgebraic_iff_isIntegral.mp (ha.extendScalars (algebraMap ℤ ℚ).injective_int)
  have is_integral_expa : IsIntegral ℚ (exp a) :=
    isAlgebraic_iff_isIntegral.mp (h.extendScalars (algebraMap ℤ ℚ).injective_int)
  refine by
    simpa [Fin.forall_fin_succ] using linearIndependent_exp' ![a, 0] ?_ ?_ ![1, -exp a] ?_ ?_
  · intro i; fin_cases i
    exacts [is_integral_a, isIntegral_zero]
  · intro i j; fin_cases i, j <;> simp [a0.symm, *]
  · intro i; fin_cases i; exacts [isIntegral_one, is_integral_expa.neg]
  · simp

theorem transcendental_e : Transcendental ℤ (exp 1) :=
  transcendental_exp one_ne_zero isAlgebraic_one

theorem transcendental_log {u : ℂ} (hu0 : Complex.log u ≠ 0) (hu : IsAlgebraic ℤ u) :
    Transcendental ℤ (Complex.log u) := by
  intro h
  have := transcendental_exp hu0 h
  rw [Complex.exp_log (by aesop)] at this
  contradiction

/-! ## Hermite–Lindemann

`DiazModulus.HermiteLindemann` unfolds to
`∀ a : ℂ, a ≠ 0 → IsAlgebraic ℚ a → Transcendental ℚ (Complex.exp a)`.
Given `a ≠ 0` algebraic with `exp a` algebraic, the two exponents `a` and `0` are distinct
and integral over `ℚ`, and the two coefficients `1` and `-exp a` are integral over `ℚ`, while
`1 * exp a + (-exp a) * exp 0 = 0`; so `linearIndependent_exp'` forces the coefficient vector
to vanish, contradicting `1 ≠ 0`. -/
open DiazModulus in
theorem DiazModulus.hermite_lindemann_holds : HermiteLindemann := by
  intro a ha0 ha hexp
  have h1 : IsIntegral ℚ a := isAlgebraic_iff_isIntegral.mp ha
  have h2 : IsIntegral ℚ (Complex.exp a) := isAlgebraic_iff_isIntegral.mp hexp
  refine by
    simpa [Fin.forall_fin_succ] using
      linearIndependent_exp' ![a, 0] ?_ ?_ ![1, -Complex.exp a] ?_ ?_
  · intro i; fin_cases i
    exacts [h1, isIntegral_zero]
  · intro i j; fin_cases i, j <;> simp [ha0.symm, *]
  · intro i; fin_cases i; exacts [isIntegral_one, h2.neg]
  · simp

end
end
end

end HLReplayPacket

section RootFullPacket
set_option autoImplicit false

namespace PhaseEncodedQGE
namespace TemplateProof

open Matrix

@[simp] theorem flip_same {n : ℕ} (x : Outcome n) (i : Fin n) :
    flip x i i = !x i := by simp [flip]

@[simp] theorem flip_other {n : ℕ} (x : Outcome n) (i j : Fin n) (h : j ≠ i) :
    flip x i j = x j := by simp [flip, Function.update_of_ne h]

theorem eq_flip_iff {n : ℕ} (x y : Outcome n) (i : Fin n) :
    y = flip x i ↔ y i = !x i ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    intro j hj
    simp [hj]
  · rintro ⟨hi, hrest⟩
    funext j
    by_cases hj : j = i
    · subst j; simpa using hi
    · simpa [hj] using (hrest j hj).symm

theorem site_X_entry {n : ℕ} (x y : Outcome n) (i : Fin n) :
    site (pauli .X) i x y = if y = flip x i then 1 else 0 := by
  classical
  simp only [eq_flip_iff]
  simp only [site, pauli, QAlgorithms.pauliX, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · try simp only [h, if_true, mul_one, and_true]
    cases hx : x i <;> cases hy : y i <;> simp
  · simp [h]

theorem site_Y_entry {n : ℕ} (x y : Outcome n) (i : Fin n) :
    site (pauli .Y) i x y =
      if y = flip x i then -Complex.I * (spin x i : ℂ) else 0 := by
  classical
  simp only [eq_flip_iff]
  simp only [site, pauli, QAlgorithms.pauliY, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · try simp only [h, if_true, mul_one, and_true]
    cases hx : x i <;> cases hy : y i <;> simp [spin, hx, hy]
  · simp [h]

@[simp] theorem site_X_mulVec {n : ℕ} (f : Outcome n → ℂ) (x : Outcome n) (i : Fin n) :
    (site (pauli .X) i *ᵥ f) x = f (flip x i) := by
  classical
  simp [Matrix.mulVec, dotProduct, site_X_entry]

@[simp] theorem site_Y_mulVec {n : ℕ} (f : Outcome n → ℂ) (x : Outcome n) (i : Fin n) :
    (site (pauli .Y) i *ᵥ f) x = -Complex.I * (spin x i : ℂ) * f (flip x i) := by
  classical
  simp [Matrix.mulVec, dotProduct, site_Y_entry]

@[simp] theorem rot_zero (P : Axis) : rot P 0 = 1 := by
  simp [rot]

@[simp] theorem mixer_zero (n : ℕ) (P : Axis) : mixer (n := n) P 0 = 1 := by
  classical
  ext x y
  simp only [mixer, Matrix.of_apply, rot_zero, Matrix.one_apply]
  by_cases hxy : x = y
  · subst y; simp
  · have hex : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
    obtain ⟨i, hi⟩ := hex
    rw [if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

@[simp] theorem circuitState_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    circuitState prep P r G γ 0 x = preMixer prep r G γ x := by
  simp [circuitState, edgeMat, preMixer, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply, Pi.mul_apply]


@[simp] theorem edgePhase_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (edgePhase G γ x) = 1 := by
  classical
  unfold edgePhase
  rw [map_prod]
  apply Finset.prod_eq_one
  intro e he
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.div_re]

@[simp] theorem preMixer_normSq {n : ℕ} (prep : Outcome n → ℂ) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Complex.normSq (preMixer prep r G γ x) = Complex.normSq (prep x) := by
  simp [preMixer, map_mul, map_pow]

@[simp] theorem born_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    born prep P r G γ 0 x = Complex.normSq (prep x) := by
  simp [born]

@[simp] theorem rot_X_normSq (η : ℝ) (b : Bool) :
    Complex.normSq (rot .X η b false) =
      if b = false then Real.cos (η / 2) ^ 2 else Real.sin (η / 2) ^ 2 := by
  cases b
  · have hr : rot Axis.X η false false = (Real.cos (η / 2) : ℂ) := by
      simp [rot, pauli, QAlgorithms.pauliX]
    rw [hr, Complex.normSq_ofReal]
    simp [pow_two]
  · have hr : rot Axis.X η true false = -Complex.I * (Real.sin (η / 2) : ℂ) := by
      simp [rot, pauli, QAlgorithms.pauliX]
    rw [hr, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    simp [pow_two]

theorem cubic_maxDegree {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (v : Fin n) :
    maxDegree G = 3 := by
  unfold maxDegree
  rw [show degree G = fun _ => 3 from funext hG]
  exact Finset.sup_const ⟨v, Finset.mem_univ v⟩ 3

theorem degPrep_normSq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (x : Outcome n) :
    Complex.normSq (degPrep G η x) =
      Real.cos (η / 2) ^ (2 * (defects x).card) *
        Real.sin (η / 2) ^ (2 * (n - (defects x).card)) := by
  classical
  unfold degPrep
  rw [map_prod]
  have hh : ∀ v : Fin n,
      Complex.normSq (rot Axis.X (η * ↑(degree G v) / ↑(maxDegree G)) (x v) false) =
        if x v = false then Real.cos (η / 2) ^ 2 else Real.sin (η / 2) ^ 2 := by
    intro v
    rw [hG v, cubic_maxDegree G hG v]
    norm_num
  simp_rw [hh]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter (fun v : Fin n => ¬x v = false)).card = n - (defects x).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v : Fin n => x v = false)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold defects
    omega
  simp only [Finset.prod_const, hc, ← pow_mul]
  rfl

 theorem born_zero_deg {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (P : Axis) (r : ℕ) (x : Outcome n) :
    born (degPrep G η) P r G γ 0 x =
      Real.cos (η / 2) ^ (2 * (defects x).card) *
        Real.sin (η / 2) ^ (2 * (n - (defects x).card)) := by
  rw [born_zero, degPrep_normSq G hG]

 theorem born_zero_had {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (P : Axis)
    (r : ℕ) (x : Outcome n) :
    born (hadPrep n) P r G γ 0 x = (2 : ℝ)⁻¹ ^ n := by
  rw [born_zero]
  simp only [hadPrep, map_pow, map_inv₀, Complex.normSq_ofReal]
  rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]


end TemplateProof
end PhaseEncodedQGE


set_option autoImplicit false

namespace PhaseEncodedQGE
namespace TemplateProof
open Matrix

 theorem rot_hasDerivAt (P : Axis) (a b : Bool) :
    HasDerivAt (fun β : ℝ => rot P β a b)
      ((-Complex.I / 2) * pauli P a b) 0 := by
  have hc : HasDerivAt (fun β : ℝ => (Real.cos (β / 2) : ℂ)) 0 0 := by
    convert ((Real.hasDerivAt_cos (0 / 2)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp using 1 <;> norm_num
  have hs : HasDerivAt (fun β : ℝ => (Real.sin (β / 2) : ℂ)) (1 / 2 : ℂ) 0 := by
    convert ((Real.hasDerivAt_sin (0 / 2)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp using 1 <;> norm_num
  change HasDerivAt (fun β : ℝ => (Real.cos (β / 2) : ℂ) *
    ((1 : Matrix Bool Bool ℂ) a b) -
      (Complex.I * (Real.sin (β / 2) : ℂ)) * pauli P a b) _ 0
  apply ((hc.mul_const ((1 : Matrix Bool Bool ℂ) a b)).sub
    ((hs.const_mul Complex.I).mul_const (pauli P a b))).congr_deriv
  simp
  ring

 theorem mixer_hasDerivAt {n : ℕ} (P : Axis) (x y : Outcome n) :
    HasDerivAt (fun β : ℝ => mixer P β x y)
      ((-Complex.I / 2) * generator P x y) 0 := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    (fun i _ => rot_hasDerivAt P (x i) (y i))
  change HasDerivAt (fun β : ℝ => ∏ i : Fin n, rot P β (x i) (y i)) _ 0
  apply h.congr_deriv
  simp only [rot_zero, Matrix.one_apply, smul_eq_mul, generator,
    Matrix.sum_apply, site, Matrix.of_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have heq : (∏ j ∈ Finset.univ.erase i, if x j = y j then (1 : ℂ) else 0) =
      if ∀ j, j ≠ i → x j = y j then 1 else 0 := by
    by_cases hxy : ∀ j, j ≠ i → x j = y j
    · rw [if_pos hxy]
      apply Finset.prod_eq_one
      intro j hj
      exact if_pos (hxy j (Finset.mem_erase.mp hj).1)
    · rw [if_neg hxy]
      push_neg at hxy
      obtain ⟨j, hji, hne⟩ := hxy
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (if_neg hne)
  rw [heq]
  ring


noncomputable def powerTangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E D : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 0
  | r + 1 => D * E ^ r + E * powerTangent E D r

 theorem matrix_power_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ℝ → Matrix ι ι ℂ) (E D : Matrix ι ι ℂ)
    (hzero : C 0 = E) (hC : ∀ i j, HasDerivAt (fun β => C β i j) (D i j) 0)
    (r : ℕ) (i j : ι) :
    HasDerivAt (fun β => (C β ^ r) i j) (powerTangent E D r i j) 0 := by
  induction r generalizing i j with
  | zero => simpa [powerTangent] using hasDerivAt_const (0 : ℝ) ((1 : Matrix ι ι ℂ) i j)
  | succ r ih =>
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι))
      (fun k _ => (hC i k).mul (ih k j))
    have heq : (fun β => (C β ^ (r + 1)) i j) =
        fun β => ∑ k : ι, C β i k * (C β ^ r) k j := by
      funext β
      rw [pow_succ', Matrix.mul_apply]
    rw [heq]
    apply h.congr_deriv
    simp only [hzero, powerTangent, Matrix.add_apply, Matrix.mul_apply]
    exact Finset.sum_add_distrib

 theorem matrix_power_gen_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E S : Matrix ι ι ℂ) (c : ℂ) (r : ℕ) :
    powerTangent E (c • (S * E)) r =
      c • ∑ b ∈ Finset.Icc 1 r, E ^ (r - b) * S * E ^ b := by
  induction r with
  | zero => simp [powerTangent]
  | succ r ih =>
    rw [powerTangent, ih, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    have hs : E * (∑ b ∈ Finset.Icc 1 r, E ^ (r - b) * S * E ^ b) =
        ∑ b ∈ Finset.Icc 1 r, E ^ (r + 1 - b) * S * E ^ b := by
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hb' : b ≤ r := (Finset.mem_Icc.mp hb).2
      rw [show r + 1 - b = (r - b) + 1 by omega, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [hs]
    congr 1
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [Nat.sub_self, pow_zero, Matrix.one_mul, pow_succ', ← Matrix.mul_assoc]
    exact add_comm _ _

 theorem phase_step_hasDerivAt {n : ℕ} (P : Axis) (G : SimpleGraph (Fin n)) (γ : ℝ)
    (x y : Outcome n) :
    HasDerivAt (fun β : ℝ => (mixer (n := n) P β * edgeMat G γ) x y)
      (((-Complex.I / 2) • (generator (n := n) P * edgeMat G γ)) x y) 0 := by
  classical
  simp only [Matrix.mul_apply]
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Outcome n)))
    (fun z _ => (mixer_hasDerivAt P x z).mul_const (edgeMat G γ z y))
  apply h.congr_deriv
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

 theorem circuitState_hasDerivAt {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    HasDerivAt (fun β : ℝ => circuitState prep P r G γ β x)
      ((-Complex.I / 2) * ∑ b ∈ Finset.Icc 1 r,
        ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x) 0 := by
  classical
  have hp := matrix_power_hasDerivAt (fun β => mixer (n := n) P β * edgeMat G γ)
    (edgeMat G γ) ((-Complex.I / 2) • (generator (n := n) P * edgeMat G γ))
    (by simp) (phase_step_hasDerivAt P G γ) r
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Outcome n)))
    (fun y _ => (hp x y).mul_const (prep y))
  change HasDerivAt (fun β : ℝ => ∑ y, ((mixer (n := n) P β * edgeMat G γ) ^ r) x y * prep y) _ 0
  apply h.congr_deriv
  simp only [matrix_power_gen_tangent, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro y hy
  ring

 theorem bornDeriv_generator {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    bornDeriv prep P r G γ x =
      (starRingEnd ℂ (preMixer prep r G γ x) *
        ∑ b ∈ Finset.Icc 1 r,
          ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x).im := by
  have hd := (circuitState_hasDerivAt prep P r G γ x).norm_sq
  have heq : (fun β : ℝ => born prep P r G γ β x) =
      fun β => ‖circuitState prep P r G γ β x‖ ^ 2 := by
    funext β
    exact Complex.normSq_eq_norm_sq _
  unfold bornDeriv
  rw [heq, hd.deriv, Complex.inner, circuitState_zero]
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring

end TemplateProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof
open Matrix

noncomputable def siteWeight {n : ℕ} (P : Axis) (x : Outcome n) (i : Fin n) : ℂ :=
  match P with
  | .X => 1
  | .Y => -Complex.I * (spin x i : ℂ)

 theorem generator_mulVec {n : ℕ} (P : Axis) (f : Outcome n → ℂ) (x : Outcome n) :
    (generator P *ᵥ f) x = ∑ i : Fin n, siteWeight P x i * f (flip x i) := by
  classical
  cases P <;> simp [generator, Matrix.sum_mulVec, Finset.sum_apply, siteWeight]

 theorem phase_sandwich {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r b : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n)
    (hb : b ≤ r) (q e : Fin n → ℂ)
    (hq : ∀ i, prep (flip x i) = q i * prep x)
    (he : ∀ i, edgePhase G γ (flip x i) = edgePhase G γ x * e i) :
    ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x =
      preMixer prep r G γ x * ∑ i : Fin n, siteWeight P x i * q i * e i ^ b := by
  classical
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [edgeMat, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Pi.pow_apply,
    Pi.mul_apply, generator_mulVec]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hq, he, mul_pow]
  unfold preMixer
  have hp : edgePhase G γ x ^ (r - b) * edgePhase G γ x ^ b = edgePhase G γ x ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  calc
    _ = (edgePhase G γ x ^ (r - b) * edgePhase G γ x ^ b) * prep x *
        (siteWeight P x i * q i * e i ^ b) := by ring
    _ = _ := by rw [hp]

 theorem firstOrder_expansion {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n)
    (hp : prep x ≠ 0) (q e : Fin n → ℂ)
    (hq : ∀ i, prep (flip x i) = q i * prep x)
    (he : ∀ i, edgePhase G γ (flip x i) = edgePhase G γ x * e i) :
    firstOrder prep P r G γ x =
      ∑ b ∈ Finset.Icc 1 r, ∑ i : Fin n, (siteWeight P x i * q i * e i ^ b).im := by
  classical
  unfold firstOrder
  rw [bornDeriv_generator]
  have hphase : preMixer prep r G γ x ≠ 0 := by
    unfold preMixer
    apply mul_ne_zero _ hp
    apply pow_ne_zero
    intro h
    have hn := edgePhase_normSq G γ x
    rw [h, Complex.normSq_zero] at hn
    norm_num at hn
  have hn : Complex.normSq (preMixer prep r G γ x) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp hphase
  have hsum : (∑ b ∈ Finset.Icc 1 r,
      ((edgeMat G γ ^ (r - b) * generator P * edgeMat G γ ^ b) *ᵥ prep) x) =
      preMixer prep r G γ x * ∑ b ∈ Finset.Icc 1 r,
        ∑ i : Fin n, siteWeight P x i * q i * e i ^ b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    exact phase_sandwich prep P r b G γ x (Finset.mem_Icc.mp hb).2 q e hq he
  rw [hsum, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  rw [← circuitState_zero prep P r G γ x]
  change (Complex.normSq (circuitState prep P r G γ 0 x) *
    ∑ b ∈ Finset.Icc 1 r, ∑ i : Fin n, (siteWeight P x i * q i * e i ^ b).im) /
      Complex.normSq (circuitState prep P r G γ 0 x) = _
  exact mul_div_cancel_left₀ _ (by simpa using hn)

end TemplateProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof
open Matrix

 theorem degPrep_cubic {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (x : Outcome n) :
    degPrep G η x = ∏ v : Fin n,
      if x v then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ) := by
  classical
  unfold degPrep
  apply Finset.prod_congr rfl
  intro v hv
  rw [hG v, cubic_maxDegree G hG v]
  norm_num
  cases hx : x v <;> simp [hx, rot, pauli, QAlgorithms.pauliX, Matrix.one_apply]

 theorem degPrep_ne_zero {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (x : Outcome n) : degPrep G η x ≠ 0 := by
  classical
  rw [degPrep_cubic G hG]
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  split
  · exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs)
  · exact Complex.ofReal_ne_zero.mpr hc

 theorem degPrep_flip {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (x : Outcome n) (i : Fin n) :
    degPrep G η (flip x i) =
      (if x i then Complex.I * ((Real.tan (η / 2))⁻¹ : ℂ)
        else -Complex.I * (Real.tan (η / 2) : ℂ)) * degPrep G η x := by
  classical
  rw [degPrep_cubic G hG, degPrep_cubic G hG]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun v => if flip x i v then -Complex.I * (Real.sin (η / 2) : ℂ)
      else (Real.cos (η / 2) : ℂ)) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun v => if x v then -Complex.I * (Real.sin (η / 2) : ℂ)
      else (Real.cos (η / 2) : ℂ)) (Finset.mem_univ i)]
  have hp : (∏ v ∈ Finset.univ.erase i,
      if flip x i v then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ)) =
      ∏ v ∈ Finset.univ.erase i,
        if x v then -Complex.I * (Real.sin (η / 2) : ℂ) else (Real.cos (η / 2) : ℂ) := by
    apply Finset.prod_congr rfl
    intro v hv
    rw [flip_other x i v (Finset.mem_erase.mp hv).1]
  rw [hp, flip_same]
  have hc' : (Real.cos (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hs' : (Real.sin (η / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  cases hx : x i <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, if_false, if_true]
  · rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp
  · rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp
    simp [Complex.I_sq]

 theorem hadPrep_ne_zero (n : ℕ) (x : Outcome n) : hadPrep n x ≠ 0 := by
  simp [hadPrep, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

 theorem spinSum_eq {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (x : Outcome n) (i : Fin n) :
    spinSum G x i = 2 * (kdef G (defects x) i : ℤ) - 3 := by
  classical
  have hd : (nbrs G i ∩ defects x) = (nbrs G i).filter (fun v => x v = false) := by
    ext v
    simp [defects]
  have ht := Finset.card_filter_add_card_filter_not (s := nbrs G i) (p := fun v => x v = false)
  rw [← degree, hG] at ht
  unfold spinSum spin
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, mul_one]
  rw [kdef, hd]
  have hf : (nbrs G i).filter (fun v => x v = true) =
      (nbrs G i).filter (fun v => ¬ x v = false) := by
    ext v
    cases x v <;> simp
  rw [hf]
  have hf' : (nbrs G i).filter (fun v => ¬ x v = true) =
      (nbrs G i).filter (fun v => x v = false) := by
    ext v
    cases x v <;> simp
  rw [hf']
  omega

end TemplateProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof

 theorem exp_I_re (a : ℝ) : (Complex.exp (Complex.I * (a : ℂ))).re = Real.cos a := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

 theorem exp_I_im (a : ℝ) : (Complex.exp (Complex.I * (a : ℂ))).im = Real.sin a := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

 theorem phase_power {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n)
    (i : Fin n) (b : ℕ) :
    Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) ^ b =
      Complex.exp (Complex.I * (((b : ℝ) * γ * (spin x i : ℝ) * (spinSum G x i : ℝ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

 theorem X_local_term {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ t : ℝ) (x : Outcome n) (i : Fin n) (b : ℕ) :
    ((if x i then Complex.I * (t⁻¹ : ℂ) else -Complex.I * (t : ℂ)) *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) ^ b).im =
      if x i then t⁻¹ * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else -t * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
  rw [phase_power]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_sub, add_zero, zero_add, exp_I_re, exp_I_im]
  have hss : (spinSum G x i : ℝ) = 2 * (kdef G (defects x) i : ℝ) - 3 := by
    exact_mod_cast spinSum_eq G hG x i
  rw [hss]
  cases hx : x i <;> simp [spin, hx, Real.cos_neg, mul_assoc]

 theorem had_local_term {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ : ℝ) (x : Outcome n) (i : Fin n) :
    (Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))).im =
      if x i then -Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
  have hss : (spinSum G x i : ℝ) = 2 * (kdef G (defects x) i : ℝ) - 3 := by
    exact_mod_cast spinSum_eq G hG x i
  have he : Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) =
      Complex.exp (Complex.I * ((γ * (spin x i : ℝ) * (spinSum G x i : ℝ) : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [he, exp_I_im, hss]
  cases hx : x i <;> simp [spin, hx, mul_assoc, Real.sin_neg]

 theorem Y_local_term {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ t : ℝ) (x : Outcome n) (i : Fin n) :
    ((-Complex.I * (spin x i : ℂ)) *
      (if x i then Complex.I * (t⁻¹ : ℂ) else -Complex.I * (t : ℂ)) *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ))).im =
      if x i then t⁻¹ * Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else -t * Real.sin (γ * (2 * (kdef G (defects x) i : ℝ) - 3)) := by
  have hz := had_local_term G hG γ x i
  cases hx : x i <;> simp [spin, hx] at hz <;>
    simp [spin, hx, Complex.mul_im, Complex.mul_re, hz]

 theorem sum_by_bit {n : ℕ} (x : Outcome n) (a b : Fin n → ℝ) :
    (∑ i : Fin n, if x i then a i else b i) =
      ∑ i ∈ Finset.univ \ defects x, a i + ∑ i ∈ defects x, b i := by
  classical
  rw [Finset.sum_ite]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    cases x v <;> simp [defects]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    cases x v <;> simp [defects]

end TemplateProof
end PhaseEncodedQGE


set_option autoImplicit false

namespace PhaseEncodedQGE
namespace EdgeFlipProof

@[simp] theorem spin_flip_same {n : ℕ} (x : Outcome n) (i : Fin n) :
    spin (flip x i) i = -spin x i := by
  cases h : x i <;> simp [spin, flip, h]

@[simp] theorem spin_flip_other {n : ℕ} (x : Outcome n) (i j : Fin n) (h : j ≠ i) :
    spin (flip x i) j = spin x j := by simp [spin, flip, h]

open Classical in
noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

theorem incident_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (f : Fin n → ℤ) :
    (∑ e ∈ orientedEdges G, if e.1 = i then f e.2 else 0) +
      (∑ e ∈ orientedEdges G, if e.2 = i then f e.1 else 0) =
      ∑ j ∈ nbrs G i, f j := by
  classical
  simp only [orientedEdges, nbrs, Finset.sum_filter, Fintype.sum_prod_type]
  have hrow : (∑ x : Fin n, ∑ y : Fin n,
      if x < y ∧ G.Adj x y then (if x = i then f y else 0) else 0) =
      ∑ y : Fin n, if i < y ∧ G.Adj i y then f y else 0 := by
    simp_rw [show ∀ x y : Fin n,
      (if x < y ∧ G.Adj x y then (if x = i then f y else 0) else 0) =
      (if x = i then (if i < y ∧ G.Adj i y then f y else 0) else 0) from
        fun x y => by by_cases h : x = i <;> simp [h]]
    simp
  have hcol : (∑ x : Fin n, ∑ y : Fin n,
      if x < y ∧ G.Adj x y then (if y = i then f x else 0) else 0) =
      ∑ x : Fin n, if x < i ∧ G.Adj x i then f x else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp_rw [show ∀ y : Fin n,
      (if x < y ∧ G.Adj x y then (if y = i then f x else 0) else 0) =
      (if y = i then (if x < i ∧ G.Adj x i then f x else 0) else 0) from
        fun y => by by_cases h : y = i <;> simp [h]]
    simp
  rw [hrow, hcol, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, G.adj_comm]
  · subst j; simp
  · simp [hgt, not_lt_of_gt hgt, G.adj_comm]

noncomputable def edgeEnergy {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n) : ℤ :=
  ∑ e ∈ orientedEdges G, spin x e.1 * spin x e.2

theorem edgeEnergy_flip {n : ℕ} (G : SimpleGraph (Fin n)) (x : Outcome n) (i : Fin n) :
    edgeEnergy G (flip x i) = edgeEnergy G x - 2 * spin x i * spinSum G x i := by
  classical
  have hlocal : ∀ e ∈ orientedEdges G,
      spin (flip x i) e.1 * spin (flip x i) e.2 = spin x e.1 * spin x e.2 -
        2 * spin x i * ((if e.1 = i then spin x e.2 else 0) +
          (if e.2 = i then spin x e.1 else 0)) := by
    intro e he
    have he' := (Finset.mem_filter.mp he).2.1
    by_cases h1 : e.1 = i
    · have h2 : e.2 ≠ i := by intro h2; simp [h1, h2] at he'
      simp [h1, h2]
      ring
    · by_cases h2 : e.2 = i
      · simp [h1, h2]
        ring
      · simp [h1, h2]
  unfold edgeEnergy
  rw [Finset.sum_congr rfl hlocal, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, incident_sum]
  rfl

theorem edgePhase_eq_exp {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    edgePhase G γ x = Complex.exp (-(Complex.I * γ * (edgeEnergy G x : ℂ)) / 2) := by
  classical
  unfold edgePhase
  rw [← Complex.exp_sum]
  congr 1
  simp only [edgeEnergy, orientedEdges, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

theorem edgePhase_flip {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) (i : Fin n) :
    edgePhase G γ (flip x i) = edgePhase G γ x *
      Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)) := by
  rw [edgePhase_eq_exp, edgePhase_eq_exp, ← Complex.exp_add]
  congr 1
  rw [edgeEnergy_flip]
  push_cast
  ring

end EdgeFlipProof
end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE
namespace TemplateProof

 theorem template_X {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (r : ℕ) (x : Outcome n) :
    firstOrder (degPrep G η) .X r G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
        Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j) := by
  classical
  rw [firstOrder_expansion (degPrep G η) .X r G γ x (degPrep_ne_zero G hG η hc hs x)
    (fun i => if x i then Complex.I * ((Real.tan (η / 2))⁻¹ : ℂ)
      else -Complex.I * (Real.tan (η / 2) : ℂ))
    (fun i => Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)))
    (degPrep_flip G hG η hc hs x) (EdgeFlipProof.edgePhase_flip G γ x)]
  simp only [siteWeight, one_mul]
  simp_rw [X_local_term G hG]
  rw [Finset.sum_comm]
  have hv : (∑ i : Fin n, ∑ b ∈ Finset.Icc 1 r,
      if x i then (Real.tan (η / 2))⁻¹ * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3))
      else -Real.tan (η / 2) * Real.cos ((b : ℝ) * γ * (2 * (kdef G (defects x) i : ℝ) - 3))) =
      ∑ i : Fin n, if x i then (Real.tan (η / 2))⁻¹ * hX r γ (kdef G (defects x) i)
        else -Real.tan (η / 2) * hX r γ (kdef G (defects x) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    cases hx : x i <;> simp [hx, hX, Finset.mul_sum]
  rw [hv, sum_by_bit]
  simp only [← Finset.mul_sum, sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]

 theorem template_Y {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (hc : Real.cos (η / 2) ≠ 0) (hs : Real.sin (η / 2) ≠ 0)
    (x : Outcome n) :
    firstOrder (degPrep G η) .Y 1 G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
        Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j) := by
  classical
  rw [firstOrder_expansion (degPrep G η) .Y 1 G γ x (degPrep_ne_zero G hG η hc hs x)
    (fun i => if x i then Complex.I * ((Real.tan (η / 2))⁻¹ : ℂ)
      else -Complex.I * (Real.tan (η / 2) : ℂ))
    (fun i => Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)))
    (degPrep_flip G hG η hc hs x) (EdgeFlipProof.edgePhase_flip G γ x)]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, siteWeight]
  simp_rw [Y_local_term G hG]
  rw [sum_by_bit]
  simp only [← Finset.mul_sum, sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, hY]

 theorem template_had {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (γ : ℝ) (x : Outcome n) :
    firstOrder (hadPrep n) .X 1 G γ x =
      ∑ j ∈ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3)) -
        ∑ j ∈ Finset.univ \ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3)) := by
  classical
  rw [firstOrder_expansion (hadPrep n) .X 1 G γ x (hadPrep_ne_zero n x)
    (fun _ => 1)
    (fun i => Complex.exp (Complex.I * γ * (spin x i : ℂ) * (spinSum G x i : ℂ)))
    (by intro i; simp [hadPrep]) (EdgeFlipProof.edgePhase_flip G γ x)]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, siteWeight, one_mul]
  simp_rw [had_local_term G hG]
  rw [sum_by_bit]
  simp only [Finset.sum_neg_distrib, sub_eq_add_neg]
  exact add_comm _ _

end TemplateProof
end PhaseEncodedQGE


set_option autoImplicit false

namespace PhaseEncodedQGE.Schedule

theorem algebraic_I : IsAlgebraic ℚ Complex.I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  simpa using (isAlgebraic_one (R := ℚ) (A := ℂ)).neg

theorem cos_transcendental_of_HL
    (hl : ∀ a : ℂ, a ≠ 0 → IsAlgebraic ℚ a → Transcendental ℚ (Complex.exp a))
    {η : ℝ} (hη : η ≠ 0) (ha : IsAlgebraic ℚ η) :
    Transcendental ℚ (Real.cos η) := by
  intro hc
  have hs : IsAlgebraic ℚ (Real.sin η) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    have h := (isAlgebraic_one (R := ℚ) (A := ℝ)).sub (hc.pow 2)
    have heq : Real.sin η ^ 2 = 1 - Real.cos η ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq η]
    rwa [← heq] at h
  have he : IsAlgebraic ℚ (Complex.exp ((η : ℂ) * Complex.I)) := by
    rw [Complex.exp_mul_I]
    have hcC : IsAlgebraic ℚ ((Real.cos η : ℝ) : ℂ) := hc.algebraMap
    have hsC : IsAlgebraic ℚ ((Real.sin η : ℝ) : ℂ) := hs.algebraMap
    simpa only [← Complex.ofReal_cos, ← Complex.ofReal_sin] using
      hcC.add (hsC.mul algebraic_I)
  have hn : (η : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hη) Complex.I_ne_zero
  exact hl _ hn (ha.algebraMap.mul algebraic_I) he

theorem tan_sq_half_transcendental_of_HL
    (hl : ∀ a : ℂ, a ≠ 0 → IsAlgebraic ℚ a → Transcendental ℚ (Complex.exp a))
    {η : ℝ} (hη : η ≠ 0) (ha : IsAlgebraic ℚ η) (hc : Real.cos η ≠ -1) :
    Transcendental ℚ (Real.tan (η / 2) ^ 2) := by
  intro ht
  apply cos_transcendental_of_HL hl hη ha
  rw [Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq η hc]
  rw [div_eq_mul_inv]
  exact ((isAlgebraic_one (R := ℚ)).sub ht).mul ((isAlgebraic_one (R := ℚ)).add ht).inv


theorem cos_transcendental {η : ℝ} (hη : η ≠ 0) (ha : IsAlgebraic ℚ η) :
    Transcendental ℚ (Real.cos η) :=
  cos_transcendental_of_HL DiazModulus.hermite_lindemann_holds hη ha

theorem tan_sq_half_transcendental {η : ℝ} (hη : η ≠ 0)
    (ha : IsAlgebraic ℚ η) (hc : Real.cos η ≠ -1) :
    Transcendental ℚ (Real.tan (η / 2) ^ 2) :=
  tan_sq_half_transcendental_of_HL DiazModulus.hermite_lindemann_holds hη ha hc

theorem cos_schedule_transcendental : Transcendental ℚ (Real.cos (23 / 8 : ℝ)) := by
  apply cos_transcendental (by norm_num)
  rw [div_eq_mul_inv]
  exact (isAlgebraic_natCast (R := ℚ) (A := ℝ) 23).mul
    (isAlgebraic_natCast (R := ℚ) (A := ℝ) 8).inv

theorem tan_sq_schedule_transcendental : Transcendental ℚ (Real.tan (23 / 16 : ℝ) ^ 2) := by
  have hc : Real.cos (23 / 8 : ℝ) ≠ -1 := by
    intro h
    exact cos_schedule_transcendental (h ▸ (isAlgebraic_one (R := ℚ) (A := ℝ)).neg)
  have ha : IsAlgebraic ℚ (23 / 8 : ℝ) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_natCast (R := ℚ) (A := ℝ) 23).mul
      (isAlgebraic_natCast (R := ℚ) (A := ℝ) 8).inv
  convert tan_sq_half_transcendental (η := (23 / 8 : ℝ)) (by norm_num) ha hc using 1 <;> norm_num

theorem angle_schedule_bounds : 0 < (23 / 8 : ℝ) ∧ (23 / 8 : ℝ) < Real.pi := by
  constructor
  · norm_num
  · linarith [Real.pi_gt_d2]

theorem tan_schedule_gt_one : 1 < Real.tan (23 / 16 : ℝ) := by
  rw [← Real.tan_pi_div_four]
  apply Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
  · positivity
  · linarith [Real.pi_gt_d2]
  · linarith [Real.pi_lt_d2]

end PhaseEncodedQGE.Schedule



set_option autoImplicit false

namespace PhaseEncodedQGE.Schedule

theorem cos_two_transcendental : Transcendental ℚ (Real.cos 2) :=
  cos_transcendental (by norm_num) (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)

theorem sin_two_ne_zero : Real.sin 2 ≠ 0 := by
  intro h
  apply cos_two_transcendental
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have hc : Real.cos 2 ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq 2]
  rw [hc]
  exact isAlgebraic_one

theorem gamma_not_half_pi_integer : ¬ ∃ k : ℤ, (2 : ℝ) = Real.pi / 2 * k := by
  rintro ⟨k, hk⟩
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  apply irrational_pi.ne_rat (4 / k)
  push_cast
  apply (eq_div_iff (by exact_mod_cast hkn : (k : ℝ) ≠ 0)).mpr
  linarith

theorem hX_one_zero : hX 1 2 0 = Real.cos 6 := by
  norm_num [hX, Real.cos_neg]

theorem hX_one_one : hX 1 2 1 = Real.cos 2 := by
  norm_num [hX, Real.cos_neg]

theorem hX_two_zero : hX 2 2 0 = Real.cos 6 + Real.cos 12 := by
  norm_num [hX, Finset.sum_Icc_succ_top, Real.cos_neg]

theorem hX_two_one : hX 2 2 1 = Real.cos 2 + Real.cos 4 := by
  norm_num [hX, Finset.sum_Icc_succ_top, Real.cos_neg]

open Polynomial

theorem hX_one_gap : hX 1 2 0 ≠ hX 1 2 1 := by
  rw [hX_one_zero, hX_one_one]
  intro h
  have hc : Real.cos 6 = 4 * Real.cos 2 ^ 3 - 3 * Real.cos 2 := by
    convert Real.cos_three_mul 2 using 1 <;> norm_num
  have hp : aeval (Real.cos 2) (4 * X ^ 3 - 4 * X : Polynomial ℚ) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linarith
  have he := (transcendental_iff.mp cos_two_transcendental) _ hp
  have hh := congrArg (fun p : Polynomial ℚ => p.coeff 3) he
  norm_num [coeff_X] at hh

theorem hX_two_gap : hX 2 2 0 ≠ hX 2 2 1 := by
  rw [hX_two_zero, hX_two_one]
  intro h
  have h6 : Real.cos 6 = 4 * Real.cos 2 ^ 3 - 3 * Real.cos 2 := by
    convert Real.cos_three_mul 2 using 1 <;> norm_num
  have h4 : Real.cos 4 = 2 * Real.cos 2 ^ 2 - 1 := by
    convert Real.cos_two_mul 2 using 1 <;> norm_num
  have h12 : Real.cos 12 = 2 * Real.cos 6 ^ 2 - 1 := by
    convert Real.cos_two_mul 6 using 1 <;> norm_num
  let p : Polynomial ℚ := 32 * X ^ 6 - 48 * X ^ 4 + 4 * X ^ 3 + 16 * X ^ 2 - 4 * X
  have hp : aeval (Real.cos 2) p = 0 := by
    dsimp [p]
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    rw [h6] at h12 h
    nlinarith [h4, h12]
  have he := (transcendental_iff.mp cos_two_transcendental) _ hp
  have hh := congrArg (fun q : Polynomial ℚ => q.coeff 6) he
  norm_num [p, coeff_X] at hh

theorem tan_sq_schedule_irrational : Irrational (Real.tan (23 / 16 : ℝ) ^ 2) := by
  rintro ⟨q, hq⟩
  apply tan_sq_schedule_transcendental
  rw [← hq]
  exact isAlgebraic_ratCast ℚ q

end PhaseEncodedQGE.Schedule


set_option autoImplicit false

namespace PhaseEncodedQGE.Schedule
open Polynomial

@[simp] private theorem qmap (a : ℚ) : algebraMap ℚ ℂ a = (a : ℂ) := by
  simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) a

noncomputable def relationPoly (a b c d : ℚ) : Polynomial ℚ :=
  C (4 * (2 * a + b + 2 * c + d)) * X ^ 55 +
  C (4 * a + 2 * b - 4 * c - 2 * d) * (X ^ 78 + X ^ 32) -
  C (2 * b + 2 * d) * (X ^ 87 + X ^ 23) +
  C (d - b) * (X ^ 110 + 1 + X ^ 64 + X ^ 46)

theorem relationPoly_eq_zero (a b c d : ℚ) (h : relationPoly a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h110 := congrArg (fun p : Polynomial ℚ => p.coeff 110) h
  have h87 := congrArg (fun p : Polynomial ℚ => p.coeff 87) h
  have h55 := congrArg (fun p : Polynomial ℚ => p.coeff 55) h
  have h78 := congrArg (fun p : Polynomial ℚ => p.coeff 78) h
  simp only [relationPoly, mul_add, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_pow, coeff_one, coeff_zero] at h110 h87 h55 h78
  norm_num at h110 h87 h55 h78
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

noncomputable def spectralS (u : ℂ) : ℂ := (2 - u ^ 32 - (u ^ 32)⁻¹) / 4
noncomputable def spectralT (u : ℂ) : ℂ :=
  (2 - u ^ 23 - (u ^ 23)⁻¹) / (2 + u ^ 23 + (u ^ 23)⁻¹)

theorem relationPoly_eval_zero {u : ℂ} (hu : u ≠ 0)
    (hd : 2 + u ^ 23 + (u ^ 23)⁻¹ ≠ 0)
    (a b c d : ℚ)
    (h : (a : ℂ) + b * spectralS u + c * spectralT u +
      d * spectralT u * spectralS u = 0) :
    Polynomial.aeval u (relationPoly a b c d) = 0 := by
  have h1 : ((a : ℂ) + b * spectralS u) * (2 + u ^ 23 + (u ^ 23)⁻¹) +
      ((c : ℂ) + d * spectralS u) * (2 - u ^ 23 - (u ^ 23)⁻¹) = 0 := by
    have h' : ((a : ℂ) + b * spectralS u) +
        ((c : ℂ) + d * spectralS u) * spectralT u = 0 := by
      linear_combination h
    have hcancel : spectralT u * (2 + u ^ 23 + (u ^ 23)⁻¹) =
        2 - u ^ 23 - (u ^ 23)⁻¹ := div_mul_cancel₀ _ hd
    calc
      _ = (((a : ℂ) + b * spectralS u) +
          ((c : ℂ) + d * spectralS u) * spectralT u) *
          (2 + u ^ 23 + (u ^ 23)⁻¹) := by linear_combination -((c : ℂ) + d * spectralS u) * hcancel
      _ = 0 := by rw [h']; simp
  have h2 := congrArg (fun z : ℂ => (4 * u ^ 55) * z) h1
  simp only [mul_zero] at h2
  convert h2 using 1
  · simp only [relationPoly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
      map_one, map_ofNat]
    simp only [qmap]
    dsimp [spectralS]
    field_simp [hu]
    <;> ring

theorem spectral_linear_relation {u : ℂ} (hu : u ≠ 0)
    (hd : 2 + u ^ 23 + (u ^ 23)⁻¹ ≠ 0) (ht : Transcendental ℚ u)
    (a b c d : ℚ)
    (h : (a : ℂ) + b * spectralS u + c * spectralT u +
      d * spectralT u * spectralS u = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  relationPoly_eq_zero a b c d ((transcendental_iff.mp ht) _
    (relationPoly_eval_zero hu hd a b c d h))

end PhaseEncodedQGE.Schedule


set_option autoImplicit false

namespace PhaseEncodedQGE.Schedule

noncomputable def phaseUnit : ℂ := Complex.exp (Complex.I / 8)

theorem phaseUnit_ne_zero : phaseUnit ≠ 0 := Complex.exp_ne_zero _

theorem phaseUnit_transcendental : Transcendental ℚ phaseUnit := by
  apply DiazModulus.hermite_lindemann_holds
  · exact div_ne_zero Complex.I_ne_zero (by norm_num)
  · rw [div_eq_mul_inv]
    exact algebraic_I.mul (isAlgebraic_natCast (R := ℚ) (A := ℂ) 8).inv

theorem phaseUnit_pow (k : ℕ) :
    phaseUnit ^ k = Complex.exp ((((k : ℝ) / 8 : ℝ) : ℂ) * Complex.I) := by
  rw [phaseUnit, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem cos_eighth_multiple (k : ℕ) :
    ((Real.cos ((k : ℝ) / 8) : ℝ) : ℂ) =
      (phaseUnit ^ k + (phaseUnit ^ k)⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, phaseUnit_pow]
  have hn : -(((k : ℝ) / 8 : ℝ) : ℂ) * Complex.I =
      -((((k : ℝ) / 8 : ℝ) : ℂ) * Complex.I) := by ring
  rw [hn, Complex.exp_neg]

theorem spectralS_eq_schedule : spectralS phaseUnit = ((Real.sin 2 ^ 2 : ℝ) : ℂ) := by
  have hc := cos_eighth_multiple 32
  norm_num at hc
  have hs := congrArg Complex.ofReal (Real.sin_sq_eq_half_sub 2)
  push_cast at hs
  norm_num at hs
  rw [hc] at hs
  push_cast
  rw [hs]
  dsimp [spectralS]
  ring

theorem cos_schedule_ne_neg_one : Real.cos (23 / 8 : ℝ) ≠ -1 := by
  intro h
  apply cos_schedule_transcendental
  rw [h]
  exact (isAlgebraic_one (R := ℚ) (A := ℝ)).neg

theorem spectral_denominator_ne_zero : 2 + phaseUnit ^ 23 + (phaseUnit ^ 23)⁻¹ ≠ 0 := by
  intro h
  have hc := cos_eighth_multiple 23
  have hc' : ((Real.cos (23 / 8 : ℝ) : ℝ) : ℂ) = -1 := by
    linear_combination hc + h / 2
  exact cos_schedule_ne_neg_one (by exact_mod_cast hc')

theorem tan_sq_half_formula : Real.tan (23 / 16 : ℝ) ^ 2 =
    (1 - Real.cos (23 / 8 : ℝ)) / (1 + Real.cos (23 / 8 : ℝ)) := by
  have hden : 1 + Real.cos (23 / 8 : ℝ) ≠ 0 := by
    intro h
    apply cos_schedule_ne_neg_one
    linarith
  apply (eq_div_iff hden).mpr
  have hc := Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq
    (23 / 8 : ℝ) cos_schedule_ne_neg_one
  norm_num at hc
  have htden : 1 + Real.tan (23 / 16 : ℝ) ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff htden] at hc
  nlinarith

theorem spectralT_eq_schedule : spectralT phaseUnit = ((Real.tan (23 / 16 : ℝ) ^ 2 : ℝ) : ℂ) := by
  have hc := cos_eighth_multiple 23
  have ht := congrArg Complex.ofReal tan_sq_half_formula
  push_cast at ht
  have hc' : Complex.cos (23 / 8 : ℂ) =
      (phaseUnit ^ 23 + (phaseUnit ^ 23)⁻¹) / 2 := by simpa using hc
  rw [hc'] at ht
  push_cast
  rw [ht]
  dsimp [spectralT]
  field_simp [phaseUnit_ne_zero, spectral_denominator_ne_zero]
  <;> ring

theorem schedule_linearIndependent :
    LinearIndependent ℚ ![(1 : ℝ), Real.sin 2 ^ 2, Real.tan (23 / 16 : ℝ) ^ 2,
      Real.tan (23 / 16 : ℝ) ^ 2 * Real.sin 2 ^ 2] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hr : (g 0 : ℝ) + (g 1 : ℝ) * Real.sin 2 ^ 2 +
      (g 2 : ℝ) * Real.tan (23 / 16 : ℝ) ^ 2 +
      (g 3 : ℝ) * (Real.tan (23 / 16 : ℝ) ^ 2 * Real.sin 2 ^ 2) = 0 := by
    simpa [Fin.sum_univ_succ, Rat.smul_def, add_assoc] using hg
  have hrC : (g 0 : ℂ) + (g 1 : ℂ) * spectralS phaseUnit +
      (g 2 : ℂ) * spectralT phaseUnit +
      (g 3 : ℂ) * spectralT phaseUnit * spectralS phaseUnit = 0 := by
    rw [spectralS_eq_schedule, spectralT_eq_schedule]
    have hc := congrArg Complex.ofReal hr
    push_cast at hc ⊢
    simpa only [mul_assoc] using hc
  obtain ⟨h0, h1, h2, h3⟩ := spectral_linear_relation phaseUnit_ne_zero
    spectral_denominator_ne_zero phaseUnit_transcendental (g 0) (g 1) (g 2) (g 3) hrC
  fin_cases i <;> assumption

end PhaseEncodedQGE.Schedule


set_option autoImplicit false

namespace PhaseEncodedQGE.Schedule

theorem lemma_A_7_exact :
    (∀ η : ℝ, η ≠ 0 → IsAlgebraic ℚ η → Real.cos η ≠ -1 →
      Transcendental ℚ (Real.tan (η / 2) ^ 2)) ∧
    Transcendental ℚ (Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
    Irrational (Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
    (¬ ∃ k : ℤ, (2 : ℝ) = Real.pi / 2 * k) ∧
    hX 1 2 0 ≠ hX 1 2 1 := by
  refine ⟨fun _ hη ha hc => tan_sq_half_transcendental hη ha hc, ?_, ?_,
    gamma_not_half_pi_integer, hX_one_gap⟩
  · convert tan_sq_schedule_transcendental using 1 <;> norm_num
  · convert tan_sq_schedule_irrational using 1 <;> norm_num

theorem lemma_A_20_exact :
    LinearIndependent ℚ ![(1 : ℝ), Real.sin 2 ^ 2, Real.tan ((23 / 8 : ℝ) / 2) ^ 2,
      Real.tan ((23 / 8 : ℝ) / 2) ^ 2 * Real.sin 2 ^ 2] := by
  convert schedule_linearIndependent using 1 <;> norm_num

theorem schedule_tan_gt_one : 1 < Real.tan ((23 / 8 : ℝ) / 2) := by
  convert tan_schedule_gt_one using 1 <;> norm_num

end PhaseEncodedQGE.Schedule


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PhaseEncodedQGE
namespace LayerProof

@[fun_prop] lemma continuous_mixer {n : ℕ} (P : Axis) :
    Continuous (fun β : ℝ => (mixer (n := n) P β)) := by
  unfold mixer rot
  fun_prop

@[fun_prop] lemma continuous_state {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) :
    Continuous (fun β : ℝ => circuitState prep P r G γ β) := by
  unfold circuitState
  fun_prop

lemma continuous_born {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Continuous (fun β : ℝ => born prep P r G γ β x) := by
  unfold born
  fun_prop

@[fun_prop] lemma differentiable_mixer_entry {n : ℕ} (P : Axis) (x y : Outcome n) :
    Differentiable ℝ (fun β : ℝ => mixer P β x y) := by
  change Differentiable ℝ (fun β : ℝ => ∏ v : Fin n, rot P β (x v) (y v))
  unfold rot
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

lemma differentiable_mul_entry {ι : Type*} [Fintype ι]
    (f g : ℝ → Matrix ι ι ℂ)
    (hf : ∀ i j, Differentiable ℝ (fun β => f β i j))
    (hg : ∀ i j, Differentiable ℝ (fun β => g β i j)) (i j : ι) :
    Differentiable ℝ (fun β => (f β * g β) i j) := by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (hf i k).mul (hg k j))

@[fun_prop] lemma differentiable_power_entry {n : ℕ} (P : Axis) (G : SimpleGraph (Fin n))
    (γ : ℝ) (r : ℕ) (x y : Outcome n) :
    Differentiable ℝ (fun β => ((mixer (n := n) P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) ^ r) x y) := by
  induction r generalizing x y with
  | zero => simp only [pow_zero]; fun_prop
  | succ r ih =>
    simp only [pow_succ]
    exact differentiable_mul_entry
      (fun β => ((mixer (n := n) P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) ^ r))
      (fun β => (mixer (n := n) P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ))
      ih (fun a b => differentiable_mul_entry (fun β => mixer P β)
        (fun _ => edgeMat G γ) (differentiable_mixer_entry P)
        (fun _ _ => differentiable_const _) a b) x y

@[fun_prop] lemma differentiable_state_entry {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Differentiable ℝ (fun β : ℝ => circuitState prep P r G γ β x) := by
  change Differentiable ℝ (fun β => ∑ y, ((mixer (n := n) P β * edgeMat G γ : Matrix (Outcome n) (Outcome n) ℂ) ^ r) x y * prep y)
  exact Differentiable.fun_sum (fun y _ =>
    (differentiable_power_entry P G γ r x y).mul_const (prep y))

@[fun_prop] lemma differentiable_born {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    Differentiable ℝ (fun β : ℝ => born prep P r G γ β x) := by
  unfold born
  simp only [Complex.normSq_apply]
  fun_prop

lemma hasDerivAt_born {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ)
    (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) :
    HasDerivAt (fun β : ℝ => born prep P r G γ β x) (bornDeriv prep P r G γ x) 0 := by
  exact (differentiable_born prep P r G γ x 0).hasDerivAt

end LayerProof
end PhaseEncodedQGE

namespace PhaseEncodedQGE.LayerProof

lemma sort_add_separated (s t : Multiset ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ t, b ≤ a) :
    (s + t).sort (· ≥ ·) = s.sort (· ≥ ·) ++ t.sort (· ≥ ·) := by
  have hp : List.Perm ((s + t).sort (· ≥ ·)) (s.sort (· ≥ ·) ++ t.sort (· ≥ ·)) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add]
    simp
  letI : Std.Antisymm (fun a b : ℝ => b ≤ a) := ⟨fun a b hab hba => le_antisymm hba hab⟩
  apply List.Perm.eq_of_pairwise' (r := fun a b : ℝ => b ≤ a) _ _ hp
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_append]
    exact ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, by simpa using h⟩

noncomputable def outcomeDefectsEquiv (n : ℕ) : Outcome n ≃ Finset (Fin n) where
  toFun := defects
  invFun := fun s i => if i ∈ s then false else true
  left_inv x := by
    ext i
    cases hx : x i <;> simp [defects, hx]
  right_inv s := by
    ext i
    simp [defects]

lemma count_defect_layer (n m : ℕ) :
    ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).card =
      n.choose m := by
  classical
  have hc : ((Finset.univ : Finset (Fin n)).powersetCard m).card = n.choose m := by simp
  rw [← hc]
  apply Finset.card_bij (fun x _ => defects x)
  · intro x hx
    simpa using (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    exact (outcomeDefectsEquiv n).injective hxy
  · intro s hs
    refine ⟨(outcomeDefectsEquiv n).symm s, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change ((outcomeDefectsEquiv n) ((outcomeDefectsEquiv n).symm s)).card = m
      simpa using (Finset.mem_powersetCard.mp hs).2
    · exact (outcomeDefectsEquiv n).apply_symm_apply s

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE.LayerProof

lemma count_defect_before (n m : ℕ) :
    ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card < m)).card =
      ∑ i ∈ Finset.range m, n.choose i := by
  classical
  have hf := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Outcome n)) (Finset.range m) (fun x => (defects x).card)
  simpa [count_defect_layer] using hf.symm

lemma multiset_partition_by_label {α : Type*} (s : Multiset α) (label : α → ℕ) (m : ℕ) :
    s = s.filter (fun x => label x < m) + s.filter (fun x => label x = m) +
      s.filter (fun x => m < label x) := by
  classical
  ext x
  simp only [Multiset.count_add, Multiset.count_filter]
  rcases lt_trichotomy (label x) m with h | h | h
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]

lemma sorted_fiber_block {α : Type*} (s : Multiset α) (label : α → ℕ) (f : α → ℝ) (m : ℕ)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, label a < label b → f b < f a) :
    (((s.map f).sort (· ≥ ·)).drop (s.filter (fun a => label a < m)).card).take
        (s.filter (fun a => label a = m)).card =
      ((s.filter (fun a => label a = m)).map f).sort (· ≥ ·) := by
  classical
  let lo := s.filter (fun a => label a < m)
  let mid := s.filter (fun a => label a = m)
  let hi := s.filter (fun a => m < label a)
  have h₁ : ∀ a ∈ lo.map f, ∀ b ∈ mid.map f, b ≤ a := by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.mp hb
    have ha'' := Multiset.mem_filter.mp ha'
    have hb'' := Multiset.mem_filter.mp hb'
    exact (hsep a' ha''.1 b' hb''.1 (by omega)).le
  have h₂ : ∀ a ∈ (lo.map f + mid.map f), ∀ b ∈ hi.map f, b ≤ a := by
    intro a ha b hb
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.mp hb
    have hb'' := Multiset.mem_filter.mp hb'
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
      have ha'' := Multiset.mem_filter.mp ha'
      exact (hsep a' ha''.1 b' hb''.1 (by omega)).le
    · obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.mp ha
      have ha'' := Multiset.mem_filter.mp ha'
      exact (hsep a' ha''.1 b' hb''.1 (by omega)).le
  have hs : s.map f = lo.map f + mid.map f + hi.map f := by
    rw [multiset_partition_by_label s label m]
    simp only [Multiset.map_add]
    rfl
  rw [hs, sort_add_separated _ _ h₂, sort_add_separated _ _ h₁]
  simp [List.append_assoc, lo, mid, hi]

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE.LayerProof

lemma weight_strict_decreasing (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (n i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
    a ^ j * b ^ (n - j) < a ^ i * b ^ (n - i) := by
  have hb : 0 < b := ha.trans hab
  have hk : j - i ≠ 0 := by omega
  have hp : a ^ (j - i) < b ^ (j - i) := pow_lt_pow_left₀ hab ha.le hk
  have hj : j = i + (j - i) := by omega
  have hn : n - i = (n - j) + (j - i) := by omega
  calc
    a ^ j * b ^ (n - j) = (a ^ i * b ^ (n - j)) * a ^ (j - i) := by
      nth_rw 1 [hj]
      rw [pow_add]
      ring
    _ < (a ^ i * b ^ (n - j)) * b ^ (j - i) :=
      mul_lt_mul_of_pos_left hp (mul_pos (pow_pos ha _) (pow_pos hb _))
    _ = a ^ i * b ^ (n - i) := by rw [hn, pow_add]; ring

lemma degree_weights_strict (η : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (n i j : ℕ) (hij : i < j) (hjn : j ≤ n) :
    Real.cos (η / 2) ^ (2 * j) * Real.sin (η / 2) ^ (2 * (n - j)) <
      Real.cos (η / 2) ^ (2 * i) * Real.sin (η / 2) ^ (2 * (n - i)) := by
  have hc : 0 < Real.cos (η / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin (η / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.tan_eq_sin_div_cos] at ht
  have hcs : Real.cos (η / 2) < Real.sin (η / 2) := by
    have hh := (lt_div_iff₀ hc).mp ht
    simpa using hh
  have hsq : Real.cos (η / 2) ^ 2 < Real.sin (η / 2) ^ 2 := by nlinarith
  simpa only [pow_mul] using weight_strict_decreasing
    (Real.cos (η / 2) ^ 2) (Real.sin (η / 2) ^ 2) (sq_pos_of_pos hc) hsq n i j hij hjn

end PhaseEncodedQGE.LayerProof

namespace PhaseEncodedQGE.LayerProof
open Filter Topology

lemma layer_occupancy (n : ℕ) (η γ : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (P : Axis) (r : ℕ) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G : SimpleGraph (Fin n), IsCubic G → ∀ m : ℕ,
      block (degPrep G η) P r G γ β m =
        (((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep G η) P r G γ β)).sort (· ≥ ·) := by
  classical
  have hevent : ∀ᶠ β in 𝓝 (0 : ℝ),
      ∀ G : {G : SimpleGraph (Fin n) // IsCubic G}, ∀ x y : Outcome n,
        (defects x).card < (defects y).card →
          born (degPrep G.val η) P r G.val γ β y < born (degPrep G.val η) P r G.val γ β x := by
    apply Filter.eventually_all.mpr
    intro G
    apply Filter.eventually_all.mpr
    intro x
    apply Filter.eventually_all.mpr
    intro y
    by_cases hxy : (defects x).card < (defects y).card
    · have hz : born (degPrep G.val η) P r G.val γ 0 y <
          born (degPrep G.val η) P r G.val γ 0 x := by
        rw [TemplateProof.born_zero_deg G.val G.property η γ P r y,
          TemplateProof.born_zero_deg G.val G.property η γ P r x]
        exact degree_weights_strict η hη0 hηπ ht n _ _ hxy
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp))
      have hv : ∀ᶠ β in 𝓝 (0 : ℝ),
          born (degPrep G.val η) P r G.val γ β y < born (degPrep G.val η) P r G.val γ β x :=
        (isOpen_lt (continuous_born _ P r G.val γ y)
          (continuous_born _ P r G.val γ x)).mem_nhds hz
      filter_upwards [hv] with β hβ
      exact fun _ => hβ
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (hxy h))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨ε, hε, ?_⟩
  intro β hβ G hG m
  have hβball : β ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Real.dist_eq, abs_of_pos hβ.1] using hβ.2
  have hs := he hβball
  have hsort := sorted_fiber_block (Finset.univ : Finset (Outcome n)).val
    (fun x => (defects x).card) (born (degPrep G η) P r G γ β) m
    (fun a _ b _ hab => hs ⟨G, hG⟩ a b hab)
  have hc0 : (((Finset.univ : Finset (Outcome n)).val).filter
      (fun x => (defects x).card < m)).card = ∑ i ∈ Finset.range m, n.choose i :=
    count_defect_before n m
  have hcm : (((Finset.univ : Finset (Outcome n)).val).filter
      (fun x => (defects x).card = m)).card = n.choose m := count_defect_layer n m
  rw [hc0, hcm] at hsort
  simpa only [block, sortedReadout, Finset.filter_val] using hsort

end PhaseEncodedQGE.LayerProof


set_option autoImplicit false

open Filter Topology

namespace PhaseEncodedQGE.Determination

section Decoder
variable {ι α : Type*} [Inhabited α]

open Classical in
noncomputable def valueDecoder (f : ι → ℝ) (label : ι → α) (v : ℝ) : α :=
  if h : ∃ i, f i = v then label (Classical.choose h) else default

lemma valueDecoder_apply (f : ι → ℝ) (label : ι → α)
    (h : ∀ i j, f i = f j → label i = label j) (i : ι) :
    valueDecoder f label (f i) = label i := by
  classical
  unfold valueDecoder
  split_ifs with hx
  · exact h _ _ (Classical.choose_spec hx)
  · exact False.elim (hx ⟨i, rfl⟩)

/-- Equality of value multisets recovers equality of label histograms whenever each value
identifies its label. The indices need not be distinct and multiplicities are retained. -/
theorem map_labels_eq_of_map_values_eq (f : ι → ℝ) (label : ι → α)
    (h : ∀ i j, f i = f j → label i = label j)
    (s t : Multiset ι) (hst : s.map f = t.map f) : s.map label = t.map label := by
  have hd : valueDecoder f label ∘ f = label := by
    funext i
    exact valueDecoder_apply f label h i
  have hh := congrArg (Multiset.map (valueDecoder f label)) hst
  simpa only [Multiset.map_map, hd] using hh

end Decoder

/-- A finite collection of differentiable readout functions has one punctured neighbourhood
on which equality of values can only occur between equal derivative labels. -/
theorem eventually_value_identifies_label {ι α : Type*} [Finite ι]
    (f : ι → ℝ → ℝ) (d : ι → ℝ) (label : ι → α)
    (hf : ∀ i, HasDerivAt (f i) (d i) 0)
    (hd : ∀ i j, d i = d j → label i = label j) :
    ∀ᶠ β in 𝓝[≠] (0 : ℝ), ∀ i j, f i β = f j β → label i = label j := by
  classical
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hl : label i = label j
  · exact Filter.Eventually.of_forall (fun _ _ => hl)
  · have hderiv : d i - d j ≠ 0 := by
      intro hz
      exact hl (hd i j (sub_eq_zero.mp hz))
    have hne : ∀ᶠ β in 𝓝[≠] (0 : ℝ), f i β - f j β ≠ 0 :=
      ((hf i).sub (hf j)).eventually_ne hderiv
    filter_upwards [hne] with β hβ heq
    exact False.elim (hβ (sub_eq_zero.mpr heq))

/-- Explicit positive-angle interval form of finite derivative separation. -/
theorem exists_positive_interval_value_identifies_label {ι α : Type*} [Finite ι]
    (f : ι → ℝ → ℝ) (d : ι → ℝ) (label : ι → α)
    (hf : ∀ i, HasDerivAt (f i) (d i) 0)
    (hd : ∀ i j, d i = d j → label i = label j) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ i j,
      f i β = f j β → label i = label j := by
  have h := eventually_value_identifies_label f d label hf hd
  rcases Metric.mem_nhdsWithin_iff.mp h with ⟨ε, hε, he⟩
  refine ⟨ε, hε, ?_⟩
  intro β hβ
  exact he ⟨by simpa [Real.dist_eq, abs_of_pos hβ.1] using hβ.2,
    by simpa using ne_of_gt hβ.1⟩

/-- Uniform recovery of arbitrary finite label histograms from equal readout-value multisets.
This is the finite-family perturbation step used after layer occupancy has identified a rank block. -/
theorem exists_positive_interval_histogram_recovery {ι α : Type*} [Finite ι] [Inhabited α]
    (f : ι → ℝ → ℝ) (d : ι → ℝ) (label : ι → α)
    (hf : ∀ i, HasDerivAt (f i) (d i) 0)
    (hd : ∀ i j, d i = d j → label i = label j) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ s t : Multiset ι,
      s.map (fun i => f i β) = t.map (fun i => f i β) → s.map label = t.map label := by
  obtain ⟨β₀, hβ₀, h⟩ := exists_positive_interval_value_identifies_label f d label hf hd
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ s t hst
  exact map_labels_eq_of_map_values_eq (fun i => f i β) label (h β hβ) s t hst


/-- Irrational weighting separates two integer count coordinates. -/
theorem irrational_weighted_pair_injective (τ : ℝ) (hτ : Irrational τ)
    (a b a' b' : ℤ)
    (h : (b : ℝ) - τ * a = b' - τ * a') : a = a' ∧ b = b' := by
  have ha : a = a' := by
    by_contra hne
    have hi := hτ.mul_intCast (sub_ne_zero.mpr hne)
    apply hi.ne_int (b - b')
    push_cast
    linarith
  refine ⟨ha, ?_⟩
  have hb : (b : ℝ) = b' := by rw [ha] at h; linarith
  exact_mod_cast hb

/-- The exact affine readout in Corollary A.6 identifies both extremal counts. -/
theorem x_affine_readout_injective (t H C E : ℝ) (ht : t ≠ 0) (hH : H ≠ 0)
    (hirr : Irrational (t ^ 2)) (a b a' b' : ℤ)
    (h : (H * (b : ℝ) + C) / t - t * (H * (a : ℝ) + E) =
      (H * (b' : ℝ) + C) / t - t * (H * (a' : ℝ) + E)) : a = a' ∧ b = b' := by
  apply irrational_weighted_pair_injective (t ^ 2) hirr a b a' b'
  have h' := congrArg (fun z : ℝ => z * t) h
  field_simp [ht] at h'
  apply (mul_left_cancel₀ hH)
  nlinarith [h']

/-- Grouping a finite sum by the four possible cubic-neighbour counts. -/
theorem sum_group_four {ι : Type*} (s : Finset ι) (k : ι → ℕ) (h : ℕ → ℝ)
    (hk : ∀ i ∈ s, k i ≤ 3) :
    (∑ i ∈ s, h (k i)) =
      ((s.filter (fun i => k i = 0)).card : ℝ) * h 0 +
      ((s.filter (fun i => k i = 1)).card : ℝ) * h 1 +
      ((s.filter (fun i => k i = 2)).card : ℝ) * h 2 +
      ((s.filter (fun i => k i = 3)).card : ℝ) * h 3 := by
  classical
  have hf := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := Finset.range 4) (g := k)
    (fun i hi => Finset.mem_range.mpr (by have := hk i hi; omega)) (fun i => h (k i))
  calc
    (∑ i ∈ s, h (k i)) = ∑ j ∈ Finset.range 4, ∑ i ∈ s with k i = j, h (k i) := hf.symm
    _ = ∑ j ∈ Finset.range 4, ((s.filter (fun i => k i = j)).card : ℝ) * h j := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = ∑ i ∈ s with k i = j, h j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by simp
    _ = _ := by norm_num [Finset.sum_range_succ]

/-- The profile counts cover all vertices in a cubic neighbourhood-count partition. -/
theorem count_group_four {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (hk : ∀ i ∈ s, k i ≤ 3) :
    ((s.filter (fun i => k i = 0)).card : ℝ) +
      ((s.filter (fun i => k i = 1)).card : ℝ) +
      ((s.filter (fun i => k i = 2)).card : ℝ) +
      ((s.filter (fun i => k i = 3)).card : ℝ) = (s.card : ℝ) := by
  simpa using (sum_group_four s k (fun _ => (1 : ℝ)) hk).symm



/-- The independent four-number basis in Theorem A.21 separates the four odd-reading
coordinates in the exact Y-axis affine readout. -/
theorem y_affine_readout_injective (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hLI : LinearIndependent ℚ ![(1 : ℝ), s ^ 2, t ^ 2, t ^ 2 * s ^ 2])
    (a b c d a' b' c' d' : ℤ)
    (h : ((a : ℝ) * (3 * s - 4 * s ^ 3) + b * s) / t -
        t * ((c : ℝ) * (3 * s - 4 * s ^ 3) + d * s) =
      ((a' : ℝ) * (3 * s - 4 * s ^ 3) + b' * s) / t -
        t * ((c' : ℝ) * (3 * s - 4 * s ^ 3) + d' * s)) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  let q : Fin 4 → ℚ := ![3 * ((a : ℚ) - a') + (b - b'),
    -4 * ((a : ℚ) - a'), -(3 * ((c : ℚ) - c') + (d - d')), 4 * ((c : ℚ) - c')]
  have hsum : ∑ i : Fin 4, q i • (![(1 : ℝ), s ^ 2, t ^ 2, t ^ 2 * s ^ 2] i) = 0 := by
    have h' := congrArg (fun z : ℝ => z * t) h
    field_simp [ht] at h'
    norm_num [Fin.sum_univ_succ, q, Rat.smul_def]
    nlinarith [h']
  have hc := (linearIndependent_iff'.mp hLI) Finset.univ q hsum
  have h0 := hc 0 (by simp)
  have h1 := hc 1 (by simp)
  have h2 := hc 2 (by simp)
  have h3 := hc 3 (by simp)
  change 3 * ((a : ℚ) - a') + (b - b') = 0 at h0
  change -4 * ((a : ℚ) - a') = 0 at h1
  change -(3 * ((c : ℚ) - c') + (d - d')) = 0 at h2
  change 4 * ((c : ℚ) - c') = 0 at h3
  have ha : (a : ℚ) = a' := by linarith
  have hb : (b : ℚ) = b' := by linarith
  have hcc : (c : ℚ) = c' := by linarith
  have hd : (d : ℚ) = d' := by linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hcc, by exact_mod_cast hd⟩


lemma hX_three_eq_zero (r : ℕ) (γ : ℝ) : hX r γ 3 = hX r γ 0 := by
  unfold hX
  apply Finset.sum_congr rfl
  intro b hb
  norm_num only [Nat.cast_ofNat]
  have ha : (b : ℝ) * γ * 3 = -((b : ℝ) * γ * -3) := by ring
  rw [ha, Real.cos_neg]

lemma hX_two_eq_one (r : ℕ) (γ : ℝ) : hX r γ 2 = hX r γ 1 := by
  unfold hX
  apply Finset.sum_congr rfl
  intro b hb
  norm_num only [Nat.cast_ofNat]
  have ha : (b : ℝ) * γ * 1 = -((b : ℝ) * γ * -1) := by ring
  rw [ha, Real.cos_neg]

lemma kdef_le_three {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (j : Fin n) : kdef G D j ≤ 3 := by
  calc
    kdef G D j ≤ degree G j := Finset.card_le_card Finset.inter_subset_left
    _ = 3 := hG j

lemma even_profile_sum {ι : Type*} (s : Finset ι) (k : ι → ℕ) (h : ℕ → ℝ)
    (hk : ∀ i ∈ s, k i ≤ 3) (h3 : h 3 = h 0) (h2 : h 2 = h 1) :
    (∑ i ∈ s, h (k i)) =
      (h 0 - h 1) * (((s.filter (fun i => k i = 0)).card : ℝ) +
        ((s.filter (fun i => k i = 3)).card : ℝ)) + (s.card : ℝ) * h 1 := by
  rw [sum_group_four s k h hk, h3, h2, ← count_group_four s k hk]
  ring

lemma x_sum_inside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (r : ℕ) (γ : ℝ) :
    (∑ j ∈ D, hX r γ (kdef G D j)) =
      (hX r γ 0 - hX r γ 1) * (Ein G D : ℝ) + (D.card : ℝ) * hX r γ 1 := by
  convert even_profile_sum D (kdef G D) (hX r γ)
    (fun j _ => kdef_le_three G hG D j) (hX_three_eq_zero r γ) (hX_two_eq_one r γ) using 1
  simp only [Ein, qin, Nat.cast_add]

lemma x_sum_outside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (r : ℕ) (γ : ℝ) :
    (∑ j ∈ Finset.univ \ D, hX r γ (kdef G D j)) =
      (hX r γ 0 - hX r γ 1) * (Eout G D : ℝ) + ((n : ℝ) - D.card) * hX r γ 1 := by
  convert even_profile_sum (Finset.univ \ D) (kdef G D) (hX r γ)
    (fun j _ => kdef_le_three G hG D j) (hX_three_eq_zero r γ) (hX_two_eq_one r γ) using 1
  simp only [Eout, qout, Nat.cast_add]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (show D.card ≤ n by simpa using Finset.card_le_univ D)]

/-- The exact extremal-count readout, derived only from the raw template. -/
lemma x_extremal_formula_of_template {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (r : ℕ) (x : Outcome n)
    (htemplate : firstOrder (degPrep G η) .X r G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
      Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j)) :
    firstOrder (degPrep G η) .X r G γ x =
      ((hX r γ 0 - hX r γ 1) * (Eout G (defects x) : ℝ) +
        ((n : ℝ) - (defects x).card) * hX r γ 1) / Real.tan (η / 2) -
      Real.tan (η / 2) * ((hX r γ 0 - hX r γ 1) * (Ein G (defects x) : ℝ) +
        ((defects x).card : ℝ) * hX r γ 1) := by
  rw [htemplate, x_sum_inside G hG, x_sum_outside G hG]
  simp only [div_eq_mul_inv]
  ring


lemma sin_three_mul (γ : ℝ) : Real.sin (3 * γ) = 3 * Real.sin γ - 4 * Real.sin γ ^ 3 := by
  have h : 3 * γ = 2 * γ + γ := by ring
  rw [h, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
  have hh := congrArg (fun z : ℝ => z * Real.sin γ) (Real.sin_sq_add_cos_sq γ)
  nlinarith [hh]

lemma y_sum_inside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (γ : ℝ) :
    (∑ j ∈ D, hY γ (kdef G D j)) =
      ((oddIn G D).1 : ℝ) * Real.sin (3 * γ) +
      ((oddIn G D).2 : ℝ) * Real.sin γ := by
  rw [sum_group_four D (kdef G D) (hY γ) (fun j _ => kdef_le_three G hG D j)]
  simp only [oddIn, qin, Int.cast_sub, Int.cast_natCast, hY]
  norm_num only [Nat.cast_ofNat]
  have h3 : γ * 3 = 3 * γ := by ring
  have hn3 : γ * -3 = -(3 * γ) := by ring
  simp only [mul_one, mul_neg_one, hn3, h3, Real.sin_neg]
  ring

lemma y_sum_outside {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) (γ : ℝ) :
    (∑ j ∈ Finset.univ \ D, hY γ (kdef G D j)) =
      ((oddOut G D).1 : ℝ) * Real.sin (3 * γ) +
      ((oddOut G D).2 : ℝ) * Real.sin γ := by
  rw [sum_group_four (Finset.univ \ D) (kdef G D) (hY γ) (fun j _ => kdef_le_three G hG D j)]
  simp only [oddOut, qout, Int.cast_sub, Int.cast_natCast, hY]
  norm_num only [Nat.cast_ofNat]
  have h3 : γ * 3 = 3 * γ := by ring
  have hn3 : γ * -3 = -(3 * γ) := by ring
  simp only [mul_one, mul_neg_one, hn3, h3, Real.sin_neg]
  ring

/-- The exact four-coordinate odd-reading formula, without any numerical approximation. -/
lemma y_odd_formula_of_template {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (η γ : ℝ) (x : Outcome n)
    (htemplate : firstOrder (degPrep G η) .Y 1 G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
      Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j)) :
    firstOrder (degPrep G η) .Y 1 G γ x =
      (((oddOut G (defects x)).1 : ℝ) * (3 * Real.sin γ - 4 * Real.sin γ ^ 3) +
        ((oddOut G (defects x)).2 : ℝ) * Real.sin γ) / Real.tan (η / 2) -
      Real.tan (η / 2) *
        (((oddIn G (defects x)).1 : ℝ) * (3 * Real.sin γ - 4 * Real.sin γ ^ 3) +
          ((oddIn G (defects x)).2 : ℝ) * Real.sin γ) := by
  rw [htemplate, y_sum_inside G hG, y_sum_outside G hG, sin_three_mul]
  simp only [div_eq_mul_inv]
  ring


abbrev XRawTemplate (n : ℕ) (η γ : ℝ) (r : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)), IsCubic G → ∀ x : Outcome n,
    firstOrder (degPrep G η) .X r G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
      Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j)

abbrev YRawTemplate (n : ℕ) (η γ : ℝ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)), IsCubic G → ∀ x : Outcome n,
    firstOrder (degPrep G η) .Y 1 G γ x =
      (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
      Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j)

lemma x_firstOrder_identifies_extremal {n : ℕ} (η γ : ℝ) (r : ℕ)
    (ht : Real.tan (η / 2) ≠ 0) (hhX : hX r γ 0 ≠ hX r γ 1)
    (hirr : Irrational (Real.tan (η / 2) ^ 2)) (htemplate : XRawTemplate n η γ r)
    (G H : SimpleGraph (Fin n)) (hG : IsCubic G) (hH : IsCubic H)
    (x y : Outcome n) (hcard : (defects x).card = (defects y).card)
    (heq : firstOrder (degPrep G η) .X r G γ x = firstOrder (degPrep H η) .X r H γ y) :
    (Ein G (defects x), Eout G (defects x)) = (Ein H (defects y), Eout H (defects y)) := by
  rw [x_extremal_formula_of_template G hG η γ r x (htemplate G hG x),
    x_extremal_formula_of_template H hH η γ r y (htemplate H hH y), hcard] at heq
  obtain ⟨ha, hb⟩ := x_affine_readout_injective (Real.tan (η / 2))
    (hX r γ 0 - hX r γ 1) (((n : ℝ) - (defects y).card) * hX r γ 1)
    (((defects y).card : ℝ) * hX r γ 1) ht (sub_ne_zero.mpr hhX) hirr
    (Ein G (defects x)) (Eout G (defects x)) (Ein H (defects y)) (Eout H (defects y))
    (by simpa only [Int.cast_natCast] using heq)
  exact Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)

lemma y_firstOrder_identifies_odd {n : ℕ} (η γ : ℝ)
    (ht : Real.tan (η / 2) ≠ 0) (hs : Real.sin γ ≠ 0)
    (hLI : LinearIndependent ℚ ![(1 : ℝ), Real.sin γ ^ 2, Real.tan (η / 2) ^ 2,
      Real.tan (η / 2) ^ 2 * Real.sin γ ^ 2]) (htemplate : YRawTemplate n η γ)
    (G H : SimpleGraph (Fin n)) (hG : IsCubic G) (hH : IsCubic H)
    (x y : Outcome n)
    (heq : firstOrder (degPrep G η) .Y 1 G γ x = firstOrder (degPrep H η) .Y 1 H γ y) :
    (oddIn G (defects x), oddOut G (defects x)) =
      (oddIn H (defects y), oddOut H (defects y)) := by
  rw [y_odd_formula_of_template G hG η γ x (htemplate G hG x),
    y_odd_formula_of_template H hH η γ y (htemplate H hH y)] at heq
  obtain ⟨ha, hb, hc, hd⟩ := y_affine_readout_injective (Real.sin γ) (Real.tan (η / 2)) hs ht hLI
    (oddOut G (defects x)).1 (oddOut G (defects x)).2
    (oddIn G (defects x)).1 (oddIn G (defects x)).2
    (oddOut H (defects y)).1 (oddOut H (defects y)).2
    (oddIn H (defects y)).1 (oddIn H (defects y)).2 heq
  exact Prod.ext (Prod.ext hc hd) (Prod.ext ha hb)


lemma layer_subtype_map {n m : ℕ} {α : Type*} (f : Outcome n → α) :
    (Finset.univ : Finset {x : Outcome n // (defects x).card = m}).val.map (fun x => f x.val) =
      ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map f := by
  classical
  simpa only [Subtype.restrict_def, Function.comp_def] using
    Finset.univ_val_map_subtype_restrict f (fun x : Outcome n => (defects x).card = m)

/-- Finite uniform separation for the complete family of cubic graphs and layer outcomes.
The derivative is the derivative of the actual public Born probability. -/
theorem layer_histogram_recovery {α : Type*} [Inhabited α]
    (n m : ℕ) (η γ : ℝ) (P : Axis) (r : ℕ)
    (label : SimpleGraph (Fin n) → Outcome n → α)
    (hident : ∀ (G H : SimpleGraph (Fin n)), IsCubic G → IsCubic H →
      ∀ (x y : Outcome n), (defects x).card = m → (defects y).card = m →
        firstOrder (degPrep G η) P r G γ x = firstOrder (degPrep H η) P r H γ y →
          label G x = label H y) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ (G H : SimpleGraph (Fin n)), IsCubic G → IsCubic H →
      ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep G η) P r G γ β) =
        ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep H η) P r H γ β) →
      ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map (label G) =
        ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map (label H) := by
  classical
  let ι := {G : SimpleGraph (Fin n) // IsCubic G} × {x : Outcome n // (defects x).card = m}
  let f : ι → ℝ → ℝ := fun i β => born (degPrep i.1.val η) P r i.1.val γ β i.2.val
  let d : ι → ℝ := fun i => bornDeriv (degPrep i.1.val η) P r i.1.val γ i.2.val
  let l : ι → α := fun i => label i.1.val i.2.val
  obtain ⟨β₀, hβ₀, hb⟩ := exists_positive_interval_histogram_recovery f d l
    (fun i => LayerProof.hasDerivAt_born _ _ _ _ _ _)
    (by
      intro i j hd
      apply hident i.1.val j.1.val i.1.property j.1.property i.2.val j.2.val i.2.property j.2.property
      unfold firstOrder
      rw [TemplateProof.born_zero_deg i.1.val i.1.property,
        TemplateProof.born_zero_deg j.1.val j.1.property, i.2.property, j.2.property]
      exact congrArg (fun z : ℝ => z / (Real.cos (η / 2) ^ (2 * m) *
        Real.sin (η / 2) ^ (2 * (n - m)))) hd)
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ G H hG hH heq
  let sG : Multiset ι :=
    (Finset.univ : Finset {x : Outcome n // (defects x).card = m}).val.map
      (fun x => (⟨G, hG⟩, x))
  let sH : Multiset ι :=
    (Finset.univ : Finset {x : Outcome n // (defects x).card = m}).val.map
      (fun x => (⟨H, hH⟩, x))
  have hs : sG.map (fun i => f i β) = sH.map (fun i => f i β) := by
    simpa only [sG, sH, Multiset.map_map, Function.comp_def, f, layer_subtype_map] using heq
  have hh := hb β hβ sG sH hs
  simpa only [sG, sH, Multiset.map_map, Function.comp_def, l, layer_subtype_map] using hh


/-- Changing variables from outcomes to defect subsets preserves multiplicities exactly. -/
lemma layer_map_eq_subsets {n m : ℕ} {α : Type*} (f : Finset (Fin n) → α) :
    ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
        (fun x => f (defects x)) =
      ((Finset.univ : Finset (Fin n)).powersetCard m).val.map f := by
  classical
  have h :
      ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).map
          (LayerProof.outcomeDefectsEquiv n).toEmbedding =
        ((Finset.univ : Finset (Fin n)).powersetCard m) := by
    ext D
    constructor
    · intro hD
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hD
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro hD
      refine Finset.mem_map.mpr ⟨(LayerProof.outcomeDefectsEquiv n).symm D, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change ((LayerProof.outcomeDefectsEquiv n) ((LayerProof.outcomeDefectsEquiv n).symm D)).card = m
        rw [(LayerProof.outcomeDefectsEquiv n).apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hD).2
      · exact (LayerProof.outcomeDefectsEquiv n).apply_symm_apply D
  have hh := congrArg (fun s : Finset (Finset (Fin n)) => s.val.map f) h
  simp only [Finset.map_val, Multiset.map_map, Function.comp_def, Equiv.toEmbedding_apply] at hh
  change ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
      (fun x => f (defects x)) = _ at hh
  exact hh

lemma x_layer_recovery (n m r : ℕ) (η γ : ℝ)
    (ht : Real.tan (η / 2) ≠ 0) (hhX : hX r γ 0 ≠ hX r γ 1)
    (hirr : Irrational (Real.tan (η / 2) ^ 2)) (htemplate : XRawTemplate n η γ r) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ (G H : SimpleGraph (Fin n)), IsCubic G → IsCubic H →
      ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep G η) .X r G γ β) =
        ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep H η) .X r H γ β) → extremalHist G m = extremalHist H m := by
  obtain ⟨β₀, hβ₀, hb⟩ := layer_histogram_recovery n m η γ .X r
    (fun G x => (Ein G (defects x), Eout G (defects x)))
    (by
      intro G H hG hH x y hx hy hxy
      exact x_firstOrder_identifies_extremal η γ r ht hhX hirr htemplate G H hG hH x y
        (hx.trans hy.symm) hxy)
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ G H hG hH heq
  have hh := hb β hβ G H hG hH heq
  unfold extremalHist
  rw [← layer_map_eq_subsets (fun D => (Ein G D, Eout G D)),
    ← layer_map_eq_subsets (fun D => (Ein H D, Eout H D))]
  exact hh

lemma y_layer_recovery (n m : ℕ) (η γ : ℝ)
    (ht : Real.tan (η / 2) ≠ 0) (hs : Real.sin γ ≠ 0)
    (hLI : LinearIndependent ℚ ![(1 : ℝ), Real.sin γ ^ 2, Real.tan (η / 2) ^ 2,
      Real.tan (η / 2) ^ 2 * Real.sin γ ^ 2]) (htemplate : YRawTemplate n η γ) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ (G H : SimpleGraph (Fin n)), IsCubic G → IsCubic H →
      ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep G η) .Y 1 G γ β) =
        ((Finset.univ : Finset (Outcome n)).filter (fun x => (defects x).card = m)).val.map
          (born (degPrep H η) .Y 1 H γ β) → oddHist G m = oddHist H m := by
  obtain ⟨β₀, hβ₀, hb⟩ := layer_histogram_recovery n m η γ .Y 1
    (fun G x => (oddIn G (defects x), oddOut G (defects x)))
    (by
      intro G H hG hH x y hx hy hxy
      exact y_firstOrder_identifies_odd η γ ht hs hLI htemplate G H hG hH x y hxy)
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ G H hG hH heq
  have hh := hb β hβ G H hG hH heq
  unfold oddHist
  rw [← layer_map_eq_subsets (fun D => (oddIn G D, oddOut G D)),
    ← layer_map_eq_subsets (fun D => (oddIn H D, oddOut H D))]
  exact hh


/-- Exact X-axis determination on the published sorted rank block. The only auxiliary
input is the circuit template, proved separately from the public circuit definition. -/
theorem Main_X_determination_of_template (n m r : ℕ) (η γ : ℝ)
    (hη0 : 0 < η) (hηπ : η < Real.pi) (ht : 1 < Real.tan (η / 2))
    (hhX : hX r γ 0 ≠ hX r γ 1) (hirr : Irrational (Real.tan (η / 2) ^ 2))
    (htemplate : XRawTemplate n η γ r) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
      block (degPrep G η) .X r G γ β m = block (degPrep H η) .X r H γ β m →
        extremalHist G m = extremalHist H m := by
  obtain ⟨a, ha, hocc⟩ := LayerProof.layer_occupancy n η γ hη0 hηπ ht .X r
  obtain ⟨b, hb, hrec⟩ := x_layer_recovery n m r η γ
    (ne_of_gt (lt_trans (by norm_num) ht)) hhX hirr htemplate
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro β hβ G H hG hH heq
  have hβa : β ∈ Set.Ioo 0 a := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_left a b)⟩
  have hβb : β ∈ Set.Ioo 0 b := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_right a b)⟩
  rw [hocc β hβa G hG m, hocc β hβa H hH m] at heq
  apply hrec β hβb G H hG hH
  have hh := congrArg (fun l : List ℝ => (l : Multiset ℝ)) heq
  simpa only [Multiset.sort_eq] using hh

/-- Exact Y-axis determination on the published sorted rank block. -/
theorem Main_Y_determination_of_template (n m : ℕ) (η γ : ℝ)
    (hη0 : 0 < η) (hηπ : η < Real.pi) (ht : 1 < Real.tan (η / 2))
    (hs : Real.sin γ ≠ 0)
    (hLI : LinearIndependent ℚ ![(1 : ℝ), Real.sin γ ^ 2, Real.tan (η / 2) ^ 2,
      Real.tan (η / 2) ^ 2 * Real.sin γ ^ 2]) (htemplate : YRawTemplate n η γ) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
      block (degPrep G η) .Y 1 G γ β m = block (degPrep H η) .Y 1 H γ β m →
        oddHist G m = oddHist H m := by
  obtain ⟨a, ha, hocc⟩ := LayerProof.layer_occupancy n η γ hη0 hηπ ht .Y 1
  obtain ⟨b, hb, hrec⟩ := y_layer_recovery n m η γ
    (ne_of_gt (lt_trans (by norm_num) ht)) hs hLI htemplate
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro β hβ G H hG hH heq
  have hβa : β ∈ Set.Ioo 0 a := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_left a b)⟩
  have hβb : β ∈ Set.Ioo 0 b := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_right a b)⟩
  rw [hocc β hβa G hG m, hocc β hβa H hH m] at heq
  apply hrec β hβb G H hG hH
  have hh := congrArg (fun l : List ℝ => (l : Multiset ℝ)) heq
  simpa only [Multiset.sort_eq] using hh

end PhaseEncodedQGE.Determination


set_option autoImplicit false

namespace PhaseEncodedQGE

/-- The exact final schedule clause of Theorem A. Each circuit member has a uniform
positive interval; taking their minimum gives one interval for all three members. -/
theorem Main_schedule_of_templates
    (hX1 : ∀ n : ℕ, Determination.XRawTemplate n (23 / 8) 2 1)
    (hX2 : ∀ n : ℕ, Determination.XRawTemplate n (23 / 8) 2 2)
    (hY : ∀ n : ℕ, Determination.YRawTemplate n (23 / 8) 2) :
    Transcendental ℚ (Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
      LinearIndependent ℚ ![(1 : ℝ), Real.sin 2 ^ 2, Real.tan ((23 / 8 : ℝ) / 2) ^ 2,
        Real.tan ((23 / 8 : ℝ) / 2) ^ 2 * Real.sin 2 ^ 2] ∧
      ∀ n m : ℕ, ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n),
        IsCubic G → IsCubic H →
        (block (degPrep G (23 / 8)) .X 1 G 2 β m = block (degPrep H (23 / 8)) .X 1 H 2 β m →
          extremalHist G m = extremalHist H m) ∧
        (block (degPrep G (23 / 8)) .X 2 G 2 β m = block (degPrep H (23 / 8)) .X 2 H 2 β m →
          extremalHist G m = extremalHist H m) ∧
        (block (degPrep G (23 / 8)) .Y 1 G 2 β m = block (degPrep H (23 / 8)) .Y 1 H 2 β m →
          oddHist G m = oddHist H m) := by
  refine ⟨Schedule.lemma_A_7_exact.2.1, Schedule.lemma_A_20_exact, ?_⟩
  intro n m
  obtain ⟨a, ha, hXa⟩ := Determination.Main_X_determination_of_template n m 1 (23 / 8) 2
    Schedule.angle_schedule_bounds.1 Schedule.angle_schedule_bounds.2
    Schedule.schedule_tan_gt_one Schedule.hX_one_gap Schedule.lemma_A_7_exact.2.2.1 (hX1 n)
  obtain ⟨b, hb, hXb⟩ := Determination.Main_X_determination_of_template n m 2 (23 / 8) 2
    Schedule.angle_schedule_bounds.1 Schedule.angle_schedule_bounds.2
    Schedule.schedule_tan_gt_one Schedule.hX_two_gap Schedule.lemma_A_7_exact.2.2.1 (hX2 n)
  obtain ⟨c, hc, hYc⟩ := Determination.Main_Y_determination_of_template n m (23 / 8) 2
    Schedule.angle_schedule_bounds.1 Schedule.angle_schedule_bounds.2
    Schedule.schedule_tan_gt_one Schedule.sin_two_ne_zero Schedule.lemma_A_20_exact (hY n)
  refine ⟨min (min a b) c, lt_min (lt_min ha hb) hc, ?_⟩
  intro β hβ G H hG hH
  have hβab : β < min a b := lt_of_lt_of_le hβ.2 (min_le_left _ _)
  have hβa : β ∈ Set.Ioo 0 a := ⟨hβ.1, lt_of_lt_of_le hβab (min_le_left _ _)⟩
  have hβb : β ∈ Set.Ioo 0 b := ⟨hβ.1, lt_of_lt_of_le hβab (min_le_right _ _)⟩
  have hβc : β ∈ Set.Ioo 0 c := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_right _ _)⟩
  exact ⟨hXa β hβa G H hG hH, hXb β hβb G H hG hH, hYc β hβc G H hG hH⟩

end PhaseEncodedQGE

set_option autoImplicit false
namespace PhaseEncodedQGE

lemma preparation_trig_ne_zero (η : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi) :
    Real.cos (η / 2) ≠ 0 ∧ Real.sin (η / 2) ≠ 0 := by
  have hc : 0 < Real.cos (η / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs : 0 < Real.sin (η / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  exact ⟨ne_of_gt hc, ne_of_gt hs⟩

lemma x_raw_template (n r : ℕ) (η γ : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi) :
    Determination.XRawTemplate n η γ r := by
  obtain ⟨hc, hs⟩ := preparation_trig_ne_zero η hη0 hηπ
  intro G hG x
  exact TemplateProof.template_X G hG η γ hc hs r x

lemma y_raw_template (n : ℕ) (η γ : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi) :
    Determination.YRawTemplate n η γ := by
  obtain ⟨hc, hs⟩ := preparation_trig_ne_zero η hη0 hηπ
  intro G hG x
  exact TemplateProof.template_Y G hG η γ hc hs x

theorem theorem_A_complete :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (η γ : ℝ), Real.cos (η / 2) ≠ 0 →
      Real.sin (η / 2) ≠ 0 → ∀ r : ℕ, 1 ≤ r → ∀ x : Outcome n,
        firstOrder (degPrep G η) .X r G γ x =
          (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
            Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (η γ : ℝ), Real.cos (η / 2) ≠ 0 →
      Real.sin (η / 2) ≠ 0 → ∀ x : Outcome n,
        firstOrder (degPrep G η) .Y 1 G γ x =
          (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
            Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (γ : ℝ) (x : Outcome n),
        firstOrder (hadPrep n) .X 1 G γ x =
          ∑ j ∈ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3)) -
            ∑ j ∈ Finset.univ \ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3))) ∧
    (∀ (n m r : ℕ), 1 ≤ r → ∀ (η γ : ℝ), 0 < η → η < Real.pi → 1 < Real.tan (η / 2) →
      hX r γ 0 ≠ hX r γ 1 → Irrational (Real.tan (η / 2) ^ 2) →
      ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
        block (degPrep G η) .X r G γ β m = block (degPrep H η) .X r H γ β m →
        extremalHist G m = extremalHist H m) ∧
    (∀ (n m : ℕ) (η γ : ℝ), 0 < η → η < Real.pi → 1 < Real.tan (η / 2) → Real.sin γ ≠ 0 →
      LinearIndependent ℚ ![(1 : ℝ), Real.sin γ ^ 2, Real.tan (η / 2) ^ 2,
        Real.tan (η / 2) ^ 2 * Real.sin γ ^ 2] →
      ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
        block (degPrep G η) .Y 1 G γ β m = block (degPrep H η) .Y 1 H γ β m →
        oddHist G m = oddHist H m) ∧
    (Transcendental ℚ (Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
      LinearIndependent ℚ ![(1 : ℝ), Real.sin 2 ^ 2, Real.tan ((23 / 8 : ℝ) / 2) ^ 2,
        Real.tan ((23 / 8 : ℝ) / 2) ^ 2 * Real.sin 2 ^ 2] ∧
      ∀ n m : ℕ, ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n),
        IsCubic G → IsCubic H →
        (block (degPrep G (23 / 8)) .X 1 G 2 β m = block (degPrep H (23 / 8)) .X 1 H 2 β m →
          extremalHist G m = extremalHist H m) ∧
        (block (degPrep G (23 / 8)) .X 2 G 2 β m = block (degPrep H (23 / 8)) .X 2 H 2 β m →
          extremalHist G m = extremalHist H m) ∧
        (block (degPrep G (23 / 8)) .Y 1 G 2 β m = block (degPrep H (23 / 8)) .Y 1 H 2 β m →
          oddHist G m = oddHist H m))  := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n G hG η γ hc hs r hr x
    exact TemplateProof.template_X G hG η γ hc hs r x
  · intro n G hG η γ hc hs x
    exact TemplateProof.template_Y G hG η γ hc hs x
  · intro n G hG γ x
    exact TemplateProof.template_had G hG γ x
  · intro n m r hr η γ hη0 hηπ ht hgap hirr
    exact Determination.Main_X_determination_of_template n m r η γ hη0 hηπ ht hgap hirr
      (x_raw_template n r η γ hη0 hηπ)
  · intro n m η γ hη0 hηπ ht hs hLI
    exact Determination.Main_Y_determination_of_template n m η γ hη0 hηπ ht hs hLI
      (y_raw_template n η γ hη0 hηπ)
  · obtain ⟨hη0, hηπ⟩ := Schedule.angle_schedule_bounds
    exact Main_schedule_of_templates
      (fun n => x_raw_template n 1 (23 / 8) 2 hη0 hηπ)
      (fun n => x_raw_template n 2 (23 / 8) 2 hη0 hηπ)
      (fun n => y_raw_template n (23 / 8) 2 hη0 hηπ)

end PhaseEncodedQGE

open PhaseEncodedQGE

theorem accepted_qge_root :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (η γ : ℝ), Real.cos (η / 2) ≠ 0 →
      Real.sin (η / 2) ≠ 0 → ∀ r : ℕ, 1 ≤ r → ∀ x : Outcome n,
        firstOrder (degPrep G η) .X r G γ x =
          (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hX r γ (kdef G (defects x) j) -
            Real.tan (η / 2) * ∑ j ∈ defects x, hX r γ (kdef G (defects x) j)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (η γ : ℝ), Real.cos (η / 2) ≠ 0 →
      Real.sin (η / 2) ≠ 0 → ∀ x : Outcome n,
        firstOrder (degPrep G η) .Y 1 G γ x =
          (Real.tan (η / 2))⁻¹ * ∑ j ∈ Finset.univ \ defects x, hY γ (kdef G (defects x) j) -
            Real.tan (η / 2) * ∑ j ∈ defects x, hY γ (kdef G (defects x) j)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (γ : ℝ) (x : Outcome n),
        firstOrder (hadPrep n) .X 1 G γ x =
          ∑ j ∈ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3)) -
            ∑ j ∈ Finset.univ \ defects x, Real.sin (γ * (2 * (kdef G (defects x) j : ℝ) - 3))) ∧
    (∀ (n m r : ℕ), 1 ≤ r → ∀ (η γ : ℝ), 0 < η → η < Real.pi → 1 < Real.tan (η / 2) →
      hX r γ 0 ≠ hX r γ 1 → Irrational (Real.tan (η / 2) ^ 2) →
      ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
        block (degPrep G η) .X r G γ β m = block (degPrep H η) .X r H γ β m →
        extremalHist G m = extremalHist H m) ∧
    (∀ (n m : ℕ) (η γ : ℝ), 0 < η → η < Real.pi → 1 < Real.tan (η / 2) → Real.sin γ ≠ 0 →
      LinearIndependent ℚ ![(1 : ℝ), Real.sin γ ^ 2, Real.tan (η / 2) ^ 2,
        Real.tan (η / 2) ^ 2 * Real.sin γ ^ 2] →
      ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
        block (degPrep G η) .Y 1 G γ β m = block (degPrep H η) .Y 1 H γ β m →
        oddHist G m = oddHist H m) ∧
    (Transcendental ℚ (Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
      LinearIndependent ℚ ![(1 : ℝ), Real.sin 2 ^ 2, Real.tan ((23 / 8 : ℝ) / 2) ^ 2,
        Real.tan ((23 / 8 : ℝ) / 2) ^ 2 * Real.sin 2 ^ 2] ∧
      ∀ n m : ℕ, ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n),
        IsCubic G → IsCubic H →
        (block (degPrep G (23 / 8)) .X 1 G 2 β m = block (degPrep H (23 / 8)) .X 1 H 2 β m →
          extremalHist G m = extremalHist H m) ∧
        (block (degPrep G (23 / 8)) .X 2 G 2 β m = block (degPrep H (23 / 8)) .X 2 H 2 β m →
          extremalHist G m = extremalHist H m) ∧
        (block (degPrep G (23 / 8)) .Y 1 G 2 β m = block (degPrep H (23 / 8)) .Y 1 H 2 β m →
          oddHist G m = oddHist H m))  := PhaseEncodedQGE.theorem_A_complete

end RootFullPacket

section ScheduleBoundPacket
set_option autoImplicit false
open PhaseEncodedQGE Complex Finset

lemma sum10 (x : ℝ) : (∑ m ∈ range 10, ((x:ℂ) * I) ^ m / (m.factorial : ℂ)) =
    ((1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 : ℝ) : ℂ) +
    ((x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 : ℝ) : ℂ) * I := by
  have h2 : I ^ 2 = -1 := I_sq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, Nat.factorial]
  push_cast
  have h3 : I^3 = -I := by rw [pow_succ, h2]; ring
  have h4 : I^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, h2]; ring
  have h5 : I^5 = I := by rw [pow_succ, h4]; ring
  have h6 : I^6 = -1 := by rw [show 6 = 2*3 from rfl, pow_mul, h2]; norm_num
  have h7 : I^7 = -I := by rw [pow_succ, h6]; ring
  have h8 : I^8 = 1 := by rw [show 8 = 2*4 from rfl, pow_mul, h2]; norm_num
  have h9 : I^9 = I := by rw [pow_succ, h8]; ring
  simp only [h3, h2, pow_zero, pow_one]
  ring

lemma cos_tay (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320)| ≤ |x| ^ 10 * (11 / 36288000) := by
  have hb := Complex.exp_bound (x := (x:ℂ) * I) (by simpa using hx) (n := 10) (by norm_num)
  rw [sum10] at hb
  have hre := Complex.abs_re_le_norm (exp ((x:ℂ) * I) - (((1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 : ℝ) : ℂ) +
    ((x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 : ℝ) : ℂ) * I))
  simp only [Complex.sub_re, Complex.add_re, exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hre
  have hn : ‖(x:ℂ) * I‖ = |x| := by simp
  rw [hn] at hb
  norm_num [Nat.factorial] at hb hre ⊢
  linarith

lemma cos_iv (x a b : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) :
    (1 - b^2/2 + b^4/24 - b^6/720 + b^8/40320) - b^10 * (11/36288000) ≤ Real.cos x ∧
    Real.cos x ≤ (1 - a^2/2 + a^4/24 - a^6/720 + a^8/40320) + a^10 * (11/36288000) := by
  have hpi := Real.pi_gt_three
  have h1 : Real.cos b ≤ Real.cos x := Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hax) (by linarith) hxb
  have h2 : Real.cos x ≤ Real.cos a := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) hax
  have ta := abs_le.mp (cos_tay a (by rw [abs_of_nonneg ha]; linarith))
  have tb := abs_le.mp (cos_tay b (by rw [abs_of_nonneg (by linarith)]; linarith))
  rw [abs_of_nonneg ha] at ta
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ b)] at tb
  constructor <;> linarith [ta.1, ta.2, tb.1, tb.2]

lemma cneg (z w : ℝ) (h : z = -w) : Real.cos z = Real.cos w := by rw [h, Real.cos_neg]

lemma hX1 : hX 1 2 0 = Real.cos 6 ∧ hX 1 2 1 = Real.cos 2 := by
  constructor <;> norm_num [hX]

lemma hX2 : hX 2 2 0 = Real.cos 6 + Real.cos 12 ∧ hX 2 2 1 = Real.cos 2 + Real.cos 4 := by
  have : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by rfl
  constructor <;> norm_num [hX, this]

lemma hXg (γ : ℝ) : hX 1 γ 0 = Real.cos (3 * γ) ∧ hX 1 γ 1 = Real.cos γ := by
  constructor <;> simp [hX] <;> (try rw [Real.cos_neg]) <;> ring_nf <;> (try rw [Real.cos_neg])

lemma one_defect {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G) (v : Fin n) :
    Ein G {v} = 1 ∧ Eout G {v} = n - 4 := by
  classical
  have hk : ∀ j, kdef G {v} j = if G.Adj j v then 1 else 0 := by
    intro j
    unfold kdef
    rw [Finset.inter_singleton]
    by_cases h : G.Adj j v
    · rw [if_pos (by simp [nbrs, h]), if_pos h]; simp
    · rw [if_neg (by simp [nbrs, h]), if_neg h]; simp
  have hvv : ¬ G.Adj v v := G.irrefl
  constructor
  · unfold Ein qin
    simp only [hk]
    rw [Finset.filter_singleton, Finset.filter_singleton]
    simp [hvv]
  · unfold Eout qout
    simp only [hk]
    have h3 : (Finset.filter (fun j => (if G.Adj j v then 1 else 0) = 3) (Finset.univ \ {v})) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _; split_ifs <;> norm_num
    rw [h3, Finset.card_empty, add_zero]
    have h0 : (Finset.filter (fun j => (if G.Adj j v then 1 else 0) = 0) (Finset.univ \ {v})) =
        Finset.univ \ insert v (nbrs G v) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        Finset.mem_insert, nbrs, true_and]
      by_cases h : G.Adj j v
      · simp [h, G.adj_comm v j]
      · simp [h, G.adj_comm v j]
    rw [h0, Finset.card_univ_sdiff, Finset.card_insert_of_notMem (by simp [nbrs, hvv]),
      Fintype.card_fin]
    have := hG v
    unfold degree at this
    rw [this]

lemma sq_trick (q a b : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a^2 < q^2) (h2 : q^2 < b^2) :
    a < q ∧ q < b := by
  constructor
  · by_contra h; push Not at h
    have := pow_le_pow_left₀ hq h 2; linarith
  · by_contra h; push Not at h
    have := pow_le_pow_left₀ hb h 2; linarith

lemma cos3_iff (γ : ℝ) : Real.cos (3 * γ) = Real.cos γ ↔ ∃ k : ℤ, γ = Real.pi / 2 * k := by
  rw [Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨-2 * k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Or.inr (by rw [hk]; ring)⟩

theorem checked_qge_schedule_bound :
    |Real.tan ((23 / 8 : ℝ) / 2) ^ 2 - 55.616| < 5e-4 ∧
    (∀ n m : ℕ, n ≤ 56 → 1 ≤ m → (n : ℝ) - m < Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
    (∀ n m : ℕ, (n : ℝ) - m ≤ 54 →
      min 1 (Real.tan ((23 / 8 : ℝ) / 2) ^ 2 - ((n : ℝ) - m)) = 1) ∧
    hX 1 2 0 - hX 1 2 1 = Real.cos (3 * 2) - Real.cos 2 ∧
    |(Real.cos (3 * 2) - Real.cos 2) - 1.376| < 5e-4 ∧
    hX 2 2 0 - hX 2 2 1 = (Real.cos (3 * 2) + Real.cos (6 * 2)) - (Real.cos 2 + Real.cos (2 * 2)) ∧
    |((Real.cos (3 * 2) + Real.cos (6 * 2)) - (Real.cos 2 + Real.cos (2 * 2))) - 2.874| < 5e-4 ∧
    |(|hX 1 2 0 - hX 1 2 1| / Real.tan ((23 / 8 : ℝ) / 2)) - 0.1846| < 5e-5 ∧
    |(|hX 2 2 0 - hX 2 2 1| / Real.tan ((23 / 8 : ℝ) / 2)) - 0.3854| < 5e-5 ∧
    (∀ γ : ℝ, hX 1 γ 0 ≠ hX 1 γ 1 ↔ ¬ ∃ k : ℤ, γ = Real.pi / 2 * k) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ v : Fin n,
      Ein G {v} = 1 ∧ Eout G {v} = n - 4) := by
  have hpi1 : (3.14159265358 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi2 : Real.pi < 3.14159265359 := by linarith [Real.pi_lt_d20]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.pi / 2 - 23 / 16 := ⟨_, rfl⟩
  have hC := cos_iv y (3.14159265358/2 - 23/16) (3.14159265359/2 - 23/16) (by norm_num)
    (by rw [hy]; linarith) (by rw [hy]; linarith) (by norm_num)
  norm_num at hC
  have hC1 : (0.991129190953:ℝ) ≤ Real.cos y := by linarith [hC.1]
  have hC2 : Real.cos y ≤ 0.991129190955 := by linarith [hC.2]
  have h1 := cos_iv 1 1 1 (by norm_num) le_rfl le_rfl le_rfl
  norm_num at h1
  have hc11 : (0.540302276234:ℝ) ≤ Real.cos 1 := by linarith [h1.1]
  have hc12 : Real.cos 1 ≤ 0.540302882496 := by linarith [h1.2]
  have h6e : Real.cos 6 = Real.cos (2 * Real.pi - 6) := by
    rw [show 2 * Real.pi - 6 = -(6 - 2 * Real.pi) by ring, Real.cos_neg, Real.cos_sub_two_pi]
  have h6 := cos_iv (2 * Real.pi - 6) (2 * 3.14159265358 - 6) (2 * 3.14159265359 - 6) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  norm_num at h6
  try rw [← h6e] at h6
  have hc61 : (0.96017028665:ℝ) ≤ Real.cos 6 := by linarith [h6.1]
  have hc62 : Real.cos 6 ≤ 0.960170286658 := by linarith [h6.2]
  have h12e : Real.cos 12 = Real.cos (4 * Real.pi - 12) := by
    rw [show 4 * Real.pi - 12 = -(12 - 2 * Real.pi - 2 * Real.pi) by ring, Real.cos_neg,
      Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  have h12 := cos_iv (4 * Real.pi - 12) (4 * 3.14159265358 - 12) (4 * 3.14159265359 - 12)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at h12
  try rw [← h12e] at h12
  have hc121 : (0.843853958636:ℝ) ≤ Real.cos 12 := by linarith [h12.1]
  have hc122 : Real.cos 12 ≤ 0.843853960717 := by linarith [h12.2]
  clear hC h1 h6 h12 h6e h12e
  have hc2e : Real.cos 2 = 2 * Real.cos 1 ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have hc4e : Real.cos 4 = 2 * Real.cos 2 ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; norm_num
  have s1 := pow_le_pow_left₀ (by norm_num) hc11 2
  have s1' := pow_le_pow_left₀ (by linarith) hc12 2
  have hc21 : (-0.4161469006:ℝ) ≤ Real.cos 2 := by rw [hc2e]; norm_num at s1 s1' ⊢; linarith
  have hc22 : Real.cos 2 ≤ -0.4161455903 := by rw [hc2e]; norm_num at s1 s1' ⊢; linarith
  have s2 := pow_le_pow_left₀ (by norm_num) (show (0.4161455903:ℝ) ≤ -Real.cos 2 by linarith) 2
  have s2' := pow_le_pow_left₀ (by linarith) (show -Real.cos 2 ≤ (0.4161469006:ℝ) by linarith) 2
  rw [neg_sq] at s2 s2'
  have hc41 : (-0.6536456954:ℝ) ≤ Real.cos 4 := by rw [hc4e]; norm_num at s2 s2' ⊢; linarith
  have hc42 : Real.cos 4 ≤ -0.6536435142 := by rw [hc4e]; norm_num at s2 s2' ⊢; linarith
  -- tangent
  have hy0 : 0 < y := by rw [hy]; linarith
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by rw [hy]; linarith)
  have harg : (23 / 8 : ℝ) / 2 = Real.pi / 2 - y := by rw [hy]; ring
  have htan : Real.tan ((23 / 8 : ℝ) / 2) = Real.cos y / Real.sin y := by
    rw [harg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have htpos : 0 < Real.tan ((23 / 8 : ℝ) / 2) := by rw [htan]; exact div_pos (by linarith) hsy
  have sC := pow_le_pow_left₀ (by norm_num) hC1 2
  have sC' := pow_le_pow_left₀ (by linarith) hC2 2
  have hs2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := Real.sin_sq y
  have hT : Real.tan ((23 / 8 : ℝ) / 2) ^ 2 = Real.cos y ^ 2 / Real.sin y ^ 2 := by rw [htan, div_pow]
  have hsp : 0 < Real.sin y ^ 2 := by positivity
  have hT1 : (55.6157:ℝ) ≤ Real.tan ((23 / 8 : ℝ) / 2) ^ 2 := by
    rw [hT, le_div_iff₀ hsp, hs2]; norm_num at sC sC' ⊢; linarith
  have hT2 : Real.tan ((23 / 8 : ℝ) / 2) ^ 2 ≤ 55.6158 := by
    rw [hT, div_le_iff₀ hsp, hs2]; norm_num at sC sC' ⊢; linarith
  generalize Real.tan ((23 / 8 : ℝ) / 2) = tn at htpos hT1 hT2 ⊢
  have e62 : Real.cos (3 * 2) = Real.cos 6 := by norm_num
  have e122 : Real.cos (6 * 2) = Real.cos 12 := by norm_num
  have e42 : Real.cos (2 * 2) = Real.cos 4 := by norm_num
  rw [e62, e122, e42]
  have hd1 := hX1
  have hd2 := hX2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · intro n m hn hm
    have : (n:ℝ) ≤ 56 := by exact_mod_cast hn
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · intro n m h
    rw [min_eq_left]; linarith
  · rw [hd1.1, hd1.2]
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · rw [hd2.1, hd2.2]
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · rw [hd1.1, hd1.2, abs_of_pos (show (0:ℝ) < Real.cos 6 - Real.cos 2 by linarith)]
    have dl := pow_le_pow_left₀ (by norm_num) (show (1.3763158:ℝ) ≤ Real.cos 6 - Real.cos 2 by linarith) 2
    have du := pow_le_pow_left₀ (by linarith) (show Real.cos 6 - Real.cos 2 ≤ (1.3763172:ℝ) by linarith) 2
    have hq : ((Real.cos 6 - Real.cos 2) / tn) ^ 2 = (Real.cos 6 - Real.cos 2) ^ 2 / tn ^ 2 := div_pow _ _ _
    have htp2 : 0 < tn ^ 2 := by positivity
    have q1 : (0.18455:ℝ) ^ 2 < ((Real.cos 6 - Real.cos 2) / tn) ^ 2 := by
      rw [hq, lt_div_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have q2 : ((Real.cos 6 - Real.cos 2) / tn) ^ 2 < (0.18465:ℝ) ^ 2 := by
      rw [hq, div_lt_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have := sq_trick _ _ _ (div_nonneg (by linarith) htpos.le) (by norm_num) (by norm_num) q1 q2
    rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith [this.1, this.2]
  · rw [hd2.1, hd2.2, abs_of_pos (show (0:ℝ) < Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4) by linarith)]
    have dl := pow_le_pow_left₀ (by norm_num) (show (2.8738133:ℝ) ≤ Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4) by linarith) 2
    have du := pow_le_pow_left₀ (by linarith) (show Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4) ≤ (2.8738169:ℝ) by linarith) 2
    have hq : ((Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) / tn) ^ 2 =
      (Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) ^ 2 / tn ^ 2 := div_pow _ _ _
    have htp2 : 0 < tn ^ 2 := by positivity
    have q1 : (0.38535:ℝ) ^ 2 < ((Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) / tn) ^ 2 := by
      rw [hq, lt_div_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have q2 : ((Real.cos 6 + Real.cos 12 - (Real.cos 2 + Real.cos 4)) / tn) ^ 2 < (0.38545:ℝ) ^ 2 := by
      rw [hq, div_lt_iff₀ htp2]; norm_num at dl du ⊢; linarith
    have := sq_trick _ _ _ (div_nonneg (by linarith) htpos.le) (by norm_num) (by norm_num) q1 q2
    rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith [this.1, this.2]
  · intro γ
    rw [(hXg γ).1, (hXg γ).2]
    exact not_congr (cos3_iff γ)
  · intro n G hG v
    exact one_defect G hG v

end ScheduleBoundPacket

section LayerGapPacket
open Matrix

namespace PhaseEncodedQGE.LayerGap

private theorem abs_nat_difference {a b : ℕ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  by_cases hab : b ≤ a
  · have hc : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b + 1 ≤ a by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - b)]
    linarith
  · have hc : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    rw [abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0)]
    linarith

/-- Within a fixed layer, the magnitude of the outside difference is bounded,
whereas a nonzero inside difference is an integer of magnitude at least one. -/
theorem arithmetic_gap (t B : ℝ) (hB : B < t ^ 2) (i j i' j' : ℕ)
    (hj : (j : ℝ) ≤ B) (hj' : (j' : ℝ) ≤ B) (h : (i,j) ≠ (i',j')) :
    min 1 (t ^ 2 - B) ≤ |((j : ℝ) - j') - t ^ 2 * ((i : ℝ) - i')| := by
  by_cases hi : i = i'
  · subst i'
    have hn : j ≠ j' := fun hx => h (Prod.ext rfl hx)
    simpa only [sub_self, mul_zero, sub_zero] using (min_le_left (1 : ℝ) (t ^ 2 - B)).trans
      (abs_nat_difference hn)
  have hjb : |(j : ℝ) - j'| ≤ B := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j],
    by linarith [Nat.cast_nonneg (α := ℝ) j']⟩
  have hin : t ^ 2 ≤ |t ^ 2 * ((i : ℝ) - i')| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_nat_difference hi) (sq_nonneg t)
  let u : ℝ := (j : ℝ) - j'
  let v : ℝ := t ^ 2 * ((i : ℝ) - i')
  have htri : |v| ≤ |u - v| + |u| := by
    have ht := abs_add_le (v - u) u
    rw [sub_add_cancel, abs_sub_comm v u] at ht
    exact ht
  change min 1 (t ^ 2 - B) ≤ |u - v|
  exact (min_le_right (1 : ℝ) (t ^ 2 - B)).trans (by linarith [show t ^ 2 ≤ |v| from hin, show |u| ≤ B from hjb])

private theorem outside_extremal_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsCubic G)
    (D : Finset (Fin n)) : (Eout G D : ℝ) ≤ (n : ℝ) - D.card := by
  classical
  have hh := Determination.count_group_four (Finset.univ \ D) (kdef G D)
    (fun j _ => Determination.kdef_le_three G hG D j)
  have hc : qout G D 0 + qout G D 1 + qout G D 2 + qout G D 3 = (Finset.univ \ D).card := by
    unfold qout
    exact_mod_cast hh
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin] at hc
  have hD : D.card ≤ n := by simpa using Finset.card_le_univ D
  have hnat : Eout G D ≤ n - D.card := by
    unfold Eout
    omega
  simpa only [Nat.cast_sub hD] using (Nat.cast_le (α := ℝ)).mpr hnat

theorem layer_gap {n m r : ℕ} {η γ : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2))
    (hB : (n : ℝ) - m < Real.tan (η / 2) ^ 2)
    (G H : SimpleGraph (Fin n)) (hG : IsCubic G) (hH : IsCubic H)
    (x y : Outcome n) (hx : (defects x).card = m) (hy : (defects y).card = m)
    (hd : (Ein G (defects x), Eout G (defects x)) ≠ (Ein H (defects y), Eout H (defects y))) :
    |hX r γ 0 - hX r γ 1| * (Real.tan (η / 2))⁻¹ *
        min 1 (Real.tan (η / 2) ^ 2 - ((n : ℝ) - m)) ≤
      |firstOrder (degPrep G η) .X r G γ x - firstOrder (degPrep H η) .X r H γ y| := by
  let t := Real.tan (η / 2)
  have htp : 0 < t := lt_trans (by norm_num) ht
  have ht₀ : t ≠ 0 := htp.ne'
  have htX := x_raw_template n r η γ hη0 hηπ
  have ha := Determination.x_extremal_formula_of_template G hG η γ r x (htX G hG x)
  have hb := Determination.x_extremal_formula_of_template H hH η γ r y (htX H hH y)
  have diff :
      firstOrder (degPrep G η) .X r G γ x - firstOrder (degPrep H η) .X r H γ y =
        (hX r γ 0 - hX r γ 1) * t⁻¹ *
          (((Eout G (defects x) : ℝ) - Eout H (defects y)) -
            t ^ 2 * ((Ein G (defects x) : ℝ) - Ein H (defects y))) := by
    rw [ha, hb, hx, hy]
    change ((hX r γ 0 - hX r γ 1) * (Eout G (defects x) : ℝ) + ((n : ℝ) - m) * hX r γ 1) / t -
      t * ((hX r γ 0 - hX r γ 1) * (Ein G (defects x) : ℝ) + (m : ℝ) * hX r γ 1) -
      (((hX r γ 0 - hX r γ 1) * (Eout H (defects y) : ℝ) + ((n : ℝ) - m) * hX r γ 1) / t -
      t * ((hX r γ 0 - hX r γ 1) * (Ein H (defects y) : ℝ) + (m : ℝ) * hX r γ 1)) = _
    field_simp
    ring
  have hg := arithmetic_gap t ((n : ℝ) - m) hB (Ein G (defects x)) (Eout G (defects x))
    (Ein H (defects y)) (Eout H (defects y))
    (by simpa only [hx] using outside_extremal_le G hG (defects x))
    (by simpa only [hy] using outside_extremal_le H hH (defects y)) hd
  rw [diff, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr htp)]
  exact mul_le_mul_of_nonneg_left hg (mul_nonneg (abs_nonneg _) (inv_pos.mpr htp).le)

theorem layer_ident {n m r : ℕ} {η γ : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (hh : hX r γ 0 ≠ hX r γ 1)
    (hb : (n : ℝ) - m < Real.tan (η / 2) ^ 2 ∨ Irrational (Real.tan (η / 2) ^ 2))
    (G H : SimpleGraph (Fin n)) (hG : IsCubic G) (hH : IsCubic H)
    (x y : Outcome n) (hx : (defects x).card = m) (hy : (defects y).card = m)
    (he : firstOrder (degPrep G η) .X r G γ x = firstOrder (degPrep H η) .X r H γ y) :
    (Ein G (defects x), Eout G (defects x)) = (Ein H (defects y), Eout H (defects y)) := by
  have hp : 0 < Real.tan (η / 2) := lt_trans (by norm_num) ht
  obtain hB | hirr := hb
  · by_contra hn
    have hl := layer_gap (r := r) (γ := γ) hη0 hηπ ht hB G H hG hH x y hx hy hn
    rw [he, sub_self, abs_zero] at hl
    have hpos : 0 < |hX r γ 0 - hX r γ 1| * (Real.tan (η / 2))⁻¹ *
        min 1 (Real.tan (η / 2) ^ 2 - ((n : ℝ) - m)) :=
      mul_pos (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hh)) (inv_pos.mpr hp))
        (lt_min (by norm_num) (sub_pos.mpr hB))
    exact not_lt_of_ge hl hpos
  · exact Determination.x_firstOrder_identifies_extremal η γ r hp.ne' hh hirr
      (x_raw_template n r η γ hη0 hηπ) G H hG hH x y (hx.trans hy.symm) he

theorem layer_hist (n m r : ℕ) (η γ : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi)
    (ht : 1 < Real.tan (η / 2)) (hh : hX r γ 0 ≠ hX r γ 1)
    (hb : (n : ℝ) - m < Real.tan (η / 2) ^ 2 ∨ Irrational (Real.tan (η / 2) ^ 2)) :
    ∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
      block (degPrep G η) .X r G γ β m = block (degPrep H η) .X r H γ β m →
      extremalHist G m = extremalHist H m := by
  obtain ⟨a, ha, hocc⟩ := LayerProof.layer_occupancy n η γ hη0 hηπ ht .X r
  obtain ⟨b, hb₀, hrec⟩ := Determination.layer_histogram_recovery n m η γ .X r
    (fun G x => (Ein G (defects x), Eout G (defects x))) (layer_ident hη0 hηπ ht hh hb)
  refine ⟨min a b, lt_min ha hb₀, ?_⟩
  intro β hβ G H hG hH heq
  have hβa : β ∈ Set.Ioo 0 a := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_left a b)⟩
  have hβb : β ∈ Set.Ioo 0 b := ⟨hβ.1, lt_of_lt_of_le hβ.2 (min_le_right a b)⟩
  rw [hocc β hβa G hG m, hocc β hβa H hH m] at heq
  have hc := congrArg (fun l : List ℝ => (l : Multiset ℝ)) heq
  have hd := hrec β hβb G H hG hH (by simpa only [Multiset.sort_eq] using hc)
  unfold extremalHist
  rwa [← Determination.layer_map_eq_subsets (fun D => (Ein G D, Eout G D)),
    ← Determination.layer_map_eq_subsets (fun D => (Ein H D, Eout H D))]

end PhaseEncodedQGE.LayerGap

end LayerGapPacket

section GapProofPacket
namespace PhaseEncodedQGE

open Matrix

/-- Theorem A.8, layer determination for the X-mixer members (Miller, Lee, *Structural Accessibility in Phase-Encoded Quantum Graph Embeddings*, STOC 2027 submission (build 2026-11-03), App. A.1.2, p.15).

Fix `m ≥ 1` and suppose `t > 1`, `h_e ≠ h_o` and that either (a) `t² > n − m` or (b) `t²` is
irrational. Then on the `m`-defect layer the first-order value `p₁(x)/p₀(x)` determines the pair
`(E_in(D), E_out(D))`. Under (a), two outcomes of the layer with different pairs have first-order
values that differ by at least `|h_e − h_o| t^{−1} min{1, t² − (n − m)}`. Consequently, for all
sufficiently small `β > 0`, the sorted readout restricted to the ranks `K_{m−1}(n) + 1, …, K_m(n)`
determines the histogram of `(E_in, E_out)` over all `m`-subsets of `V(G)`. At the schedule, (b)
holds for every `n` by Lemma A.7, and (a) holds for `n − m < 55.6`.

**Formalization Note** Degree-aware preparation, cubic graphs on `Fin n`, `0 < η < π` (the
standing assumption of §2, p.5), `h_e = h^{X,r}(0)`, `h_o = h^{X,r}(1)`, every `r ≥ 1`. The first
two clauses compare outcomes of two cubic graphs `G, G'` on the same vertex set (taking `G' = G` gives
the paper's single-graph reading). "Determines the histogram" is: one `β₀ > 0` such that for all
`β ∈ (0, β₀)` and all cubic `G, H`, equal blocks imply equal histograms. The schedule is
`(η, γ) = (23/8, 2)`, so `t² = tan²(23/16)`. -/
theorem _root_.solution :
    (∀ (n m r : ℕ), 1 ≤ m → 1 ≤ r → ∀ (η γ : ℝ), 0 < η → η < Real.pi →
      1 < Real.tan (η / 2) → hX r γ 0 ≠ hX r γ 1 →
      ((n : ℝ) - m < Real.tan (η / 2) ^ 2 ∨ Irrational (Real.tan (η / 2) ^ 2)) →
      (∀ G G' : SimpleGraph (Fin n), IsCubic G → IsCubic G' → ∀ x x' : Outcome n,
        (defects x).card = m → (defects x').card = m →
        firstOrder (degPrep G η) .X r G γ x = firstOrder (degPrep G' η) .X r G' γ x' →
        (Ein G (defects x), Eout G (defects x)) = (Ein G' (defects x'), Eout G' (defects x'))) ∧
      ((n : ℝ) - m < Real.tan (η / 2) ^ 2 →
        ∀ G G' : SimpleGraph (Fin n), IsCubic G → IsCubic G' → ∀ x x' : Outcome n,
          (defects x).card = m → (defects x').card = m →
          (Ein G (defects x), Eout G (defects x)) ≠ (Ein G' (defects x'), Eout G' (defects x')) →
          |hX r γ 0 - hX r γ 1| * (Real.tan (η / 2))⁻¹ *
              min 1 (Real.tan (η / 2) ^ 2 - ((n : ℝ) - m)) ≤
            |firstOrder (degPrep G η) .X r G γ x - firstOrder (degPrep G' η) .X r G' γ x'|) ∧
      (∃ β₀ > 0, ∀ β ∈ Set.Ioo 0 β₀, ∀ G H : SimpleGraph (Fin n), IsCubic G → IsCubic H →
        block (degPrep G η) .X r G γ β m = block (degPrep H η) .X r H γ β m →
        extremalHist G m = extremalHist H m)) ∧
    (Irrational (Real.tan ((23 / 8 : ℝ) / 2) ^ 2) ∧
      ∀ n m : ℕ, (n : ℝ) - m < 55.6 → (n : ℝ) - m < Real.tan ((23 / 8 : ℝ) / 2) ^ 2)  := by
  refine ⟨?_, Schedule.lemma_A_7_exact.2.2.1, ?_⟩
  · intro n m r _ _ η γ hη0 hηπ ht hh hb
    exact ⟨LayerGap.layer_ident hη0 hηπ ht hh hb,
      fun hB => LayerGap.layer_gap hη0 hηπ ht hB,
      LayerGap.layer_hist n m r η γ hη0 hηπ ht hh hb⟩
  · intro n m hm
    exact lt_trans hm (by linarith [(abs_lt.mp checked_qge_schedule_bound.1).1])

end PhaseEncodedQGE

end GapProofPacket
