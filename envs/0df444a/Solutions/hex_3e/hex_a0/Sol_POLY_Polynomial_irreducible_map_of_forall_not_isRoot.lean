-- Prove2me | solution 1 for POLY.Polynomial.irreducible_map_of_forall_not_isRoot
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:50.761512+00:00
-- url     : https://prove2.me/submissions/2a137282-fc06-4200-bbae-fc1907f64613

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Theorems.hex_22.hex_a0.Thm_POLY_Polynomial_exists_ringHom_comp_algebraMap_eq

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/



/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/


open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]



/-- The subset-product resolvent commutes with ring homomorphisms. -/
private theorem map_subsetProdResolvent (f : T →+* U) (c : T) (n : ℕ) (M : Multiset T) :
    (subsetProdResolvent c n M).map f = subsetProdResolvent (f c) n (M.map f) := by
  simp [subsetProdResolvent, Polynomial.map_prod, Polynomial.map_multiset_prod,
    Multiset.powersetCard_map, Multiset.map_map, map_multiset_prod]



/-- Over a domain, the roots of the subset-product resolvent are the products
`∏_{a ∈ S} (c - a)` over sub-multisets `S` with `0 < |S| < n`. -/
private theorem isRoot_subsetProdResolvent_iff [IsDomain T] {c z : T} {n : ℕ} {M : Multiset T} :
    (subsetProdResolvent c n M).IsRoot z ↔
      ∃ d ∈ Finset.Ioo 0 n, ∃ S ∈ M.powersetCard d, z = (S.map (c - ·)).prod := by
  simp [subsetProdResolvent, IsRoot, eval_prod, eval_multiset_prod, Finset.prod_eq_zero_iff,
    Multiset.prod_eq_zero_iff, sub_eq_zero]

/-- The value at `c` of `∏_{a ∈ S} (X - a)` is `∏_{a ∈ S} (c - a)`. -/
private theorem eval_prod_X_sub_C (c : T) (S : Multiset T) :
    (S.map fun a ↦ X - C a).prod.eval c = (S.map (c - ·)).prod := by
  simp [eval_multiset_prod, Multiset.map_map]

/-- Over an algebraically closed field, if a monic `G` of degree `d`, `0 < d < |N|`, divides
`∏_{a ∈ N} (X - a)`, then `G(c)` is a root of the subset-product resolvent of `N`. -/
private theorem isRoot_subsetProdResolvent_eval {L : Type*} [Field L] [IsAlgClosed L] (c : L)
    {N : Multiset L} {G : L[X]} (hG : G.Monic) (hdvd : G ∣ (N.map fun a ↦ X - C a).prod)
    (h0 : 0 < G.natDegree) (hlt : G.natDegree < Multiset.card N) :
    (subsetProdResolvent c (Multiset.card N) N).IsRoot (G.eval c) := by
  have hroots : G.roots ≤ N := by
    simpa [roots_multiset_prod_X_sub_C] using roots.le_of_dvd
      (monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a).ne_zero hdvd
  have hG' := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG
    IsAlgClosed.card_roots_eq_natDegree
  refine isRoot_subsetProdResolvent_iff.2 ⟨G.natDegree, Finset.mem_Ioo.2 ⟨h0, hlt⟩, G.roots,
    Multiset.mem_powersetCard.2 ⟨hroots, IsAlgClosed.card_roots_eq_natDegree⟩, ?_⟩
  rw [← eval_prod_X_sub_C, hG']



section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

/-- The roots in `E` of a monic polynomial over `A` lie in the integral closure of `A` in `E`. -/
private theorem exists_map_val_eq_roots {F : A[X]} (hF : F.Monic) :
    ∃ N : Multiset (integralClosure A E),
      N.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots := by
  refine ⟨(F.map (algebraMap A E)).roots.attach.map fun a ↦ ⟨a.1, ?_⟩, ?_⟩
  · refine ⟨F, hF, ?_⟩
    have := (mem_roots'.1 a.2).2
    rwa [IsRoot, eval_map, ← aeval_def] at this
  · rw [Multiset.map_map]
    exact Multiset.attach_map_val _

/-- A monic polynomial over `A` that splits in `E` is the product of the factors `X - a` over its
roots in the integral closure of `A` in `E`. -/
private theorem map_integralClosure_eq_prod {F : A[X]} (hF : F.Monic)
    (hsplit : (F.map (algebraMap A E)).Splits) {N : Multiset (integralClosure A E)}
    (hN : N.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots) :
    F.map (algebraMap A (integralClosure A E)) = (N.map fun a ↦ X - C a).prod := by
  refine Polynomial.map_injective (algebraMap (integralClosure A E) E) Subtype.val_injective ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_multiset_prod,
    Multiset.map_map, hsplit.eq_prod_roots_of_monic (hF.map _), ← hN, Multiset.map_map]
  simp [Function.comp_def]

/-- **Specialization.** Let `F` be monic of positive degree over a domain `A`, split in `E ⊇ A`,
and let `R` map to the subset-product resolvent at `c` of its roots. If the specialization of
`R` under `φ : A →+* L` has no root in the field `L`, then the specialization of `F` is
irreducible. -/
theorem _root_.solution [IsDomain A] {F : A[X]} (hF : F.Monic)
    (hn : F.natDegree ≠ 0) (hsplit : (F.map (algebraMap A E)).Splits)
    (hinj : Function.Injective (algebraMap A E)) {c : ℕ} {R : A[X]}
    (hR : R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots)
    {L : Type*} [Field L] (φ : A →+* L) (h : ∀ z, ¬ (R.map φ).IsRoot z) :
    Irreducible (F.map φ) := by
  set B := integralClosure A E
  obtain ⟨N, hN⟩ := exists_map_val_eq_roots (E := E) hF
  have hcard : Multiset.card N = F.natDegree := by
    rw [← Multiset.card_map (algebraMap B E), hN, ← hsplit.natDegree_eq_card_roots,
      hF.natDegree_map]
  have hRB : R.map (algebraMap A B) = subsetProdResolvent (c : B) F.natDegree N :=
    Polynomial.map_injective (algebraMap B E) Subtype.val_injective (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hR, map_subsetProdResolvent,
        map_natCast, hN])
  have hinjB : Function.Injective (algebraMap A B) := fun a b hab ↦ hinj (by
    rw [IsScalarTower.algebraMap_apply A B E, hab, ← IsScalarTower.algebraMap_apply])
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_algebraMap_eq hinjB φ
  set ι := algebraMap L (AlgebraicClosure L)
  have hFL : (F.map φ).map ι = ((N.map ψ).map fun a ↦ X - C a).prod := by
    rw [Polynomial.map_map, ← hψ, ← Polynomial.map_map, map_integralClosure_eq_prod hF hsplit hN,
      Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)
  have hRL : (R.map φ).map ι =
      subsetProdResolvent (c : AlgebraicClosure L) F.natDegree (N.map ψ) := by
    rw [Polynomial.map_map, ← hψ, ← Polynomial.map_map, hRB, map_subsetProdResolvent, map_natCast]
  refine (hF.map φ).irreducible_iff_natDegree.2 ⟨fun h1 ↦ hn ?_, fun f g hf hg hfg ↦ ?_⟩
  · rw [← hF.natDegree_map φ, h1, natDegree_one]
  by_contra! hfg0
  have hdeg : f.natDegree + g.natDegree = F.natDegree := by
    rw [← hF.natDegree_map φ, ← hfg, hf.natDegree_mul hg]
  have hdvd : f.map ι ∣ ((N.map ψ).map fun a ↦ X - C a).prod := by
    rw [← hFL, ← hfg, Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hroot := isRoot_subsetProdResolvent_eval (c : AlgebraicClosure L) (hf.map ι) hdvd
    (by rw [natDegree_map]; exact Nat.pos_of_ne_zero hfg0.1)
    (by rw [natDegree_map, Multiset.card_map, hcard]; omega)
  rw [Multiset.card_map, hcard, ← hRL, eval_map, ← map_natCast ι, eval₂_hom,
    isRoot_map_iff ι.injective] at hroot
  exact h _ hroot

end Integral











end POLY.Polynomial

end
