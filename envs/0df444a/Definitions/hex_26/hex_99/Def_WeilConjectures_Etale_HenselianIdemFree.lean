-- Prove2me | Definitions.hex_26.hex_99.Def_WeilConjectures_Etale_HenselianIdemFree
-- name    : WeilConjectures_Etale_HenselianIdemFree
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:48.845766+00:00
-- url     : https://prove2.me/theorems/269929ea-6484-54cc-90b6-20a65723dfd2
-- title:
--   The étale algebra classifying idempotents of a free algebra
-- statement:
--   Let $C$ be an $A$-algebra with a finite basis $b=(b_i)_{i\in\iota}$.
--   - `tBasis b S`: the induced basis of $S\otimes_AC$ over an $A$-algebra $S$; `elt b S x` $=\sum_ix_i\,b_i$.
--   - `univElt b`: the universal element of $A[x_i]\otimes_AC$; `idemRel b l` the coordinates of $e^2-e$ for it.
--   - `IdemAlg b` $=A[x_i]/(\text{idemRel})$; `homIdem b S`: $A$-algebra maps `IdemAlg b` $\to S$ correspond to idempotents of $S\otimes_AC$, naturally in $S$.
--   - Idempotents lift uniquely along square-zero thickenings, so `IdemAlg b` is étale over $A$ (instance `IdemAlg.etale`).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_99.hex_20.Def_FiniteFields_Etale_HenselianEtaleEquivalence_Equivalence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The étale algebra classifying idempotents of a free algebra -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v w

variable {A : Type u} [CommRing A] {C : Type v} [CommRing C] [Algebra A C]
  {ι : Type} [Fintype ι] (b : Module.Basis ι A C)

/-- The basis of `S ⊗_A C` induced by a basis of `C`. -/
abbrev tBasis (S : Type w) [CommRing S] [Algebra A S] : Module.Basis ι S (S ⊗[A] C) :=
  Algebra.TensorProduct.basis S b

/-- The element `∑ i, x i • b i` of `S ⊗_A C`. -/
def elt (S : Type w) [CommRing S] [Algebra A S] (x : ι → S) : S ⊗[A] C :=
  ∑ i, x i • tBasis b S i

lemma repr_elt (S : Type w) [CommRing S] [Algebra A S] (x : ι → S) :
    (tBasis b S).repr (elt b S x) = Finsupp.equivFunOnFinite.symm x := by
  classical
  ext l
  simp [elt, Finsupp.single_apply]

lemma elt_repr (S : Type w) [CommRing S] [Algebra A S] (y : S ⊗[A] C) :
    elt b S (fun i ↦ (tBasis b S).repr y i) = y :=
  (tBasis b S).sum_repr y

omit [Fintype ι] in

lemma repr_map (S : Type w) (T : Type*) [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
    (φ : S →ₐ[A] T) (y : S ⊗[A] C) (l : ι) :
    (tBasis b T).repr (Algebra.TensorProduct.map φ (AlgHom.id A C) y) l =
      φ ((tBasis b S).repr y l) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    simp [Algebra.TensorProduct.basis_repr_tmul, Finsupp.mapRange_apply]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, Finsupp.add_apply, h₁, h₂]

lemma map_elt (S : Type w) (T : Type*) [CommRing S] [Algebra A S] [CommRing T] [Algebra A T]
    (φ : S →ₐ[A] T) (x : ι → S) :
    Algebra.TensorProduct.map φ (AlgHom.id A C) (elt b S x) = elt b T (fun i ↦ φ (x i)) := by
  apply (tBasis b T).repr.injective
  ext l
  rw [repr_map, repr_elt, repr_elt]
  simp

/-- The universal element of `A[x_i] ⊗_A C`. -/
def univElt : MvPolynomial ι A ⊗[A] C := elt b (MvPolynomial ι A) MvPolynomial.X

/-- The `l`-th coordinate of `e^2 - e` for the universal element `e`. -/
def idemRel (l : ι) : MvPolynomial ι A :=
  (tBasis b (MvPolynomial ι A)).repr (univElt b * univElt b - univElt b) l

/-- The `A`-algebra representing idempotents of `S ⊗_A C`. -/
abbrev IdemAlg : Type u := MvPolynomial ι A ⧸ Ideal.span (Set.range (idemRel b))

lemma aeval_idemRel (S : Type w) [CommRing S] [Algebra A S] (x : ι → S) (l : ι) :
    MvPolynomial.aeval x (idemRel b l) =
      (tBasis b S).repr (elt b S x * elt b S x - elt b S x) l := by
  rw [idemRel, ← repr_map b _ S (MvPolynomial.aeval x), map_sub, map_mul, univElt, map_elt]
  simp

lemma isIdempotentElem_elt_iff (S : Type w) [CommRing S] [Algebra A S] (x : ι → S) :
    IsIdempotentElem (elt b S x) ↔ ∀ l, MvPolynomial.aeval x (idemRel b l) = 0 := by
  simp only [aeval_idemRel]
  constructor
  · intro h l; rw [h.eq, sub_self, map_zero, Finsupp.zero_apply]
  · intro h
    have : elt b S x * elt b S x - elt b S x = 0 :=
      (tBasis b S).repr.injective (by ext l; simpa using h l)
    exact sub_eq_zero.mp this

/-- Algebra maps out of `IdemAlg b` as idempotents of `S ⊗_A C`. -/
def homIdem (S : Type w) [CommRing S] [Algebra A S] :
    (IdemAlg b →ₐ[A] S) ≃ {e : S ⊗[A] C // IsIdempotentElem e} where
  toFun ψ := ⟨elt b S fun i ↦ ψ (Ideal.Quotient.mk _ (MvPolynomial.X i)), by
    rw [isIdempotentElem_elt_iff]
    intro l
    have h : (ψ.comp (Ideal.Quotient.mkₐ A _)) = MvPolynomial.aeval
        (fun i ↦ ψ (Ideal.Quotient.mk _ (MvPolynomial.X i))) :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    rw [← h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)), map_zero]⟩
  invFun e := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun i ↦ (tBasis b S).repr e.1 i) (by
    have hle : Ideal.span (Set.range (idemRel b)) ≤
        RingHom.ker (MvPolynomial.aeval (R := A) fun i ↦ (tBasis b S).repr e.1 i) := by
      rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      exact (isIdempotentElem_elt_iff b S (fun i ↦ (tBasis b S).repr e.1 i)).mp
        (by rw [elt_repr]; exact e.2) l
    exact fun a ha ↦ hle ha)
  left_inv ψ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    simp only [repr_elt]
    erw [Ideal.Quotient.lift_mk]
    simp
  right_inv e := by
    apply Subtype.ext
    change elt b S (fun i ↦ MvPolynomial.aeval _ (MvPolynomial.X i)) = e.1
    simp only [MvPolynomial.aeval_X]
    exact elt_repr b S e.1

lemma homIdem_coe (S : Type w) [CommRing S] [Algebra A S] (ψ : IdemAlg b →ₐ[A] S) :
    (homIdem b S ψ : S ⊗[A] C) = elt b S fun i ↦ ψ (Ideal.Quotient.mk _ (MvPolynomial.X i)) :=
  rfl

lemma homIdem_naturality (S : Type w) (T : Type*) [CommRing S] [Algebra A S] [CommRing T]
    [Algebra A T] (φ : S →ₐ[A] T) (ψ : IdemAlg b →ₐ[A] S) :
    (homIdem b T (φ.comp ψ) : T ⊗[A] C) =
      Algebra.TensorProduct.map φ (AlgHom.id A C) (homIdem b S ψ) := by
  rw [homIdem_coe, homIdem_coe, map_elt]
  rfl

include b in

lemma bijective_idem_map_of_sq_eq_bot (S : Type w) [CommRing S] [Algebra A S] (J : Ideal S)
    (hJ : J ^ 2 = ⊥) :
    Function.Bijective (fun e : {e : S ⊗[A] C // IsIdempotentElem e} ↦
      (⟨Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A J) (AlgHom.id A C) e.1,
        e.2.map _⟩ : {e : (S ⧸ J) ⊗[A] C // IsIdempotentElem e})) := by
  let π := (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A J) (AlgHom.id A C)).toRingHom
  have hsurj : Function.Surjective π := by
    intro y
    refine ⟨elt b S fun i ↦ Ideal.Quotient.mk_surjective ((tBasis b _).repr y i) |>.choose, ?_⟩
    change Algebra.TensorProduct.map _ _ (elt b S _) = y
    rw [map_elt]
    conv_rhs => rw [← elt_repr b _ y]
    congr 1
    funext i
    exact (Ideal.Quotient.mk_surjective ((tBasis b _).repr y i)).choose_spec
  have hnil : ∀ x ∈ RingHom.ker π, IsNilpotent x := by
    intro x hx
    have hc : ∀ l, (tBasis b S).repr x l ∈ J := fun l ↦ by
      have h := repr_map b S (S ⧸ J) (Ideal.Quotient.mkₐ A J) x l
      rw [show Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A J) (AlgHom.id A C) x = 0 from hx,
        map_zero, Finsupp.zero_apply] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
    refine ⟨2, ?_⟩
    rw [← elt_repr b S x, pow_two, elt, Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    rw [smul_mul_smul_comm]
    have : (tBasis b S).repr x l * (tBasis b S).repr x m = 0 := by
      have h := Ideal.mul_mem_mul (hc l) (hc m)
      rw [← pow_two, hJ, Ideal.mem_bot] at h
      exact h
    rw [this, zero_smul]
  constructor
  · intro e₁ e₂ h
    have h' : π e₁.1 = π e₂.1 := congrArg Subtype.val h
    obtain ⟨e', -, huniq⟩ := existsUnique_isIdempotentElem_eq_of_ker_isNilpotent π hnil
      (π e₂.1) ⟨_, rfl⟩ (e₂.2.map π)
    exact Subtype.ext ((huniq _ ⟨e₁.2, h'⟩).trans (huniq _ ⟨e₂.2, rfl⟩).symm)
  · intro ē
    obtain ⟨e', he', hπ⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hnil ē.1
      (hsurj ē.1) ē.2
    exact ⟨⟨e', he'⟩, Subtype.ext hπ⟩

/-- The algebra representing idempotents is étale. Registered as an instance. -/
instance IdemAlg.etale : Algebra.Etale A (IdemAlg b) where
  finitePresentation := .quotient (Submodule.fg_span (Set.finite_range _))
  formallyEtale := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro S _ _ J hJ
    have hcomp : ((Ideal.Quotient.mkₐ A J).comp : (IdemAlg b →ₐ[A] S) → _) =
        (homIdem b (S ⧸ J)).symm ∘ (fun e : {e : S ⊗[A] C // IsIdempotentElem e} ↦
          (⟨Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A J) (AlgHom.id A C) e.1,
            e.2.map _⟩ : {e : (S ⧸ J) ⊗[A] C // IsIdempotentElem e})) ∘ homIdem b S := by
      funext ψ
      apply (homIdem b (S ⧸ J)).injective
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
      exact Subtype.ext (homIdem_naturality b S (S ⧸ J) _ ψ)
    rw [hcomp]
    exact (homIdem b (S ⧸ J)).symm.bijective.comp
      ((bijective_idem_map_of_sq_eq_bot b S J hJ).comp (homIdem b S).bijective)

end WeilConjectures.Etale.HenselPair


