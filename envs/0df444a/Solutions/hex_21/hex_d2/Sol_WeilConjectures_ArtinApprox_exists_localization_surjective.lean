-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.exists_localization_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:35.003919+00:00
-- url     : https://prove2.me/submissions/33db7699-6e83-47d6-8f08-08bcb7898776

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.exists_localization_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

variable {K : Type u} [Field K]

/-- A local essentially finite type algebra with finite residue field is a quotient of a localized polynomial ring -/
theorem _root_.solution (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B]
    [Algebra.EssFiniteType K B] (hB : Module.Finite K (ResidueField B)) :
    ∃ (n : ℕ) (𝔪 : Ideal (MvPolynomial (Fin n) K)) (_ : 𝔪.IsMaximal),
      Module.Finite K (MvPolynomial (Fin n) K ⧸ 𝔪) ∧
      (Algebra.IsSeparable K (ResidueField B) →
        Algebra.IsSeparable K (MvPolynomial (Fin n) K ⧸ 𝔪)) ∧
      ∃ π : Localization.AtPrime 𝔪 →+* B, Function.Surjective π := by
  classical
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff K B).mp ‹_›
  let n := σ.card
  let b : Fin n → B := fun i ↦ (σ.equivFin.symm i : B)
  have hrange : Set.range b = (σ : Set B) := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨σ.equivFin ⟨x, hx⟩, by simp [b]⟩⟩
    rintro ⟨i, rfl⟩
    exact (σ.equivFin.symm i).2
  let φ : MvPolynomial (Fin n) K →ₐ[K] B := aeval b
  have hadj : Algebra.adjoin K (σ : Set B) = φ.range := by
    rw [← hrange, Algebra.adjoin_range_eq_range_aeval]
  let ψ : MvPolynomial (Fin n) K →ₐ[K] ResidueField B :=
    (IsScalarTower.toAlgHom K B (ResidueField B)).comp φ
  let 𝔪 : Ideal (MvPolynomial (Fin n) K) := RingHom.ker ψ
  have hψ : ∀ p, ψ p = residue B (φ p) := fun p ↦ rfl

  have hfin : Module.Finite K (MvPolynomial (Fin n) K ⧸ 𝔪) :=
    Module.Finite.of_injective (Ideal.kerLiftAlg ψ).toLinearMap (Ideal.kerLiftAlg_injective ψ)
  have h𝔪 : 𝔪.IsMaximal := by
    have : 𝔪.IsPrime := RingHom.ker_isPrime ψ
    refine Ideal.Quotient.maximal_of_isField _ ?_
    exact (Algebra.IsIntegral.isField_iff_isField (algebraMap K _).injective).mp
      (Field.toIsField K)
  have hsep : Algebra.IsSeparable K (ResidueField B) →
      Algebra.IsSeparable K (MvPolynomial (Fin n) K ⧸ 𝔪) := fun _ ↦ by
    letI : Field (MvPolynomial (Fin n) K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    exact Algebra.IsSeparable.of_algHom K (ResidueField B) (Ideal.kerLiftAlg ψ)
  refine ⟨n, 𝔪, h𝔪, hfin, hsep, ?_⟩

  have hunit : ∀ s : 𝔪.primeCompl, IsUnit (φ.toRingHom (s : MvPolynomial (Fin n) K)) := by
    intro s
    have hs : ψ s ≠ 0 := fun h0 ↦ s.2 (RingHom.mem_ker.mpr h0)
    rw [hψ] at hs
    exact (residue_ne_zero_iff_isUnit _).mp hs
  let π : Localization.AtPrime 𝔪 →+* B := IsLocalization.lift (M := 𝔪.primeCompl) hunit
  refine ⟨π, fun x ↦ ?_⟩
  obtain ⟨t, ht, htu, hxt⟩ := hσ x
  rw [hadj] at ht hxt
  obtain ⟨q, rfl⟩ := ht
  obtain ⟨p, hp⟩ := hxt
  have hq : q ∈ 𝔪.primeCompl := by
    intro hq
    have : ψ q = 0 := RingHom.mem_ker.mp hq
    rw [hψ] at this
    exact (residue_ne_zero_iff_isUnit _).mpr htu this
  refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔪) p ⟨q, hq⟩, ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  change φ p = φ q * x
  exact hp.trans (mul_comm _ _)

end WeilConjectures.ArtinApprox
end

end
