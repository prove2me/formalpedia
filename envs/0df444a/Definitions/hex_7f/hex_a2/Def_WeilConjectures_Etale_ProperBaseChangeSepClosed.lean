-- Prove2me | Definitions.hex_7f.hex_a2.Def_WeilConjectures_Etale_ProperBaseChangeSepClosed
-- name    : WeilConjectures_Etale_ProperBaseChangeSepClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:39.633996+00:00
-- url     : https://prove2.me/theorems/7fa2108c-a278-5d12-bfa1-78185bf5a464
-- title:
--   A point of an étale scheme over a separably closed field is determined by its image point
-- statement:
--   Let $\Omega$ be a separably closed field.
--
--   - `Etale.ProperBaseChange.algHom_ext_of_etale_of_isSepClosed`: let $A$ be an étale $\Omega$-algebra and $K$ a field extension of $\Omega$. Two $\Omega$-algebra homomorphisms $A\to K$ with the same kernel are equal.
--   - `Etale.ProperBaseChange.hom_ext_of_etale_of_isSepClosed`: let $p_V\colon V\to\operatorname{Spec}\Omega$ be an étale morphism and $K$ a field. Two morphisms $a,b\colon\operatorname{Spec}K\to V$ with $a\,;p_V=b\,;p_V$ and with the same image point in $V$ are equal.
--
--   **Formalization Note.** Schemes and fields are in universe $0$. The file declares further variables (a morphism $f\colon X\to S$ and a sheaf) not used by these statements; it contains no base change theorem.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Unit

variable {S X : Scheme.{0}} (f : X ⟶ S)

section Agree

variable {T : Scheme.{0}} {G : FiniteFields.Etale.SmallEtaleAbelianSheaf T}

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

end Agree


lemma _root_.WeilConjectures.Etale.ProperBaseChange.algHom_ext_of_etale_of_isSepClosed {Ω A K : Type} [Field Ω] [IsSepClosed Ω] [CommRing A]
    [Algebra Ω A] [Algebra.Etale Ω A] [Field K] [Algebra Ω K] (φ ψ : A →ₐ[Ω] K)
    (hker : RingHom.ker φ = RingHom.ker ψ) : φ = ψ := by
  classical
  haveI := Algebra.FormallyUnramified.finite_of_free Ω A
  haveI : IsArtinianRing A := isArtinian_of_tower Ω inferInstance
  haveI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed Ω A
  let δ : PrimeSpectrum A → A := fun p ↦ e.symm (Pi.single p (1 : Ω))
  have hδ : ∀ p i, e (δ p) i = (Pi.single p (1 : Ω) : PrimeSpectrum A → Ω) i := fun p i ↦ by
    simp only [δ, AlgEquiv.apply_symm_apply]
  -- sur l'indice `p` où `χ (δ p) ≠ 0`, `χ x = e x p`
  have hval : ∀ (χ : A →ₐ[Ω] K) (p : PrimeSpectrum A), χ (δ p) ≠ 0 →
      ∀ x, χ x = algebraMap Ω K (e x p) := by
    intro χ p hp x
    let y := x - algebraMap Ω A (e x p)
    have hy : y * δ p = 0 := by
      apply e.injective
      funext i
      rw [map_mul, map_zero, Pi.mul_apply, hδ, map_sub, AlgEquiv.commutes, Pi.sub_apply]
      by_cases hi : i = p
      · subst hi
        simp
      · simp [Pi.single_apply, hi]
    have h0 : χ y = 0 := by
      have := congrArg χ hy
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hp
    have : χ x = χ y + χ (algebraMap Ω A (e x p)) := by
      rw [← map_add]
      congr 1
      simp [y]
    rw [this, h0, zero_add, AlgHom.commutes]
  have hex : ∀ χ : A →ₐ[Ω] K, ∃ p, χ (δ p) ≠ 0 := by
    intro χ
    by_contra h
    push_neg at h
    have hsum : ∑ p, δ p = 1 := by
      apply e.injective
      funext i
      rw [map_sum, map_one, Finset.sum_apply]
      simp only [hδ, Pi.one_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_apply, Ne.symm hj])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simp
    have := congrArg χ hsum
    rw [map_sum, map_one, Finset.sum_eq_zero (fun p _ ↦ h p)] at this
    exact zero_ne_one this
  obtain ⟨p, hp⟩ := hex φ
  obtain ⟨q, hq⟩ := hex ψ
  have hpq : p = q := by
    by_contra hne
    have h1 : ψ (δ p) = 0 := by
      rw [hval ψ q hq, hδ, Pi.single_apply, if_neg (Ne.symm hne), map_zero]
    have h2 : δ p ∈ RingHom.ker ψ := h1
    rw [← hker] at h2
    exact hp h2
  subst hpq
  ext x
  rw [hval φ p hp, hval ψ p hq]


theorem _root_.WeilConjectures.Etale.ProperBaseChange.hom_ext_of_etale_of_isSepClosed {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {V : Scheme.{0}} (pV : V ⟶ Spec (.of Ω)) [Etale pV] {K : Type} [Field K]
    (a b : Spec (.of K) ⟶ V) (hab : a ≫ pV = b ≫ pV)
    (hpt : a (default : Spec (.of K)) = b default) : a = b := by
  have hsub : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let x := a (default : Spec (.of K))
  let 𝒰 := V.affineOpenCover
  let R := 𝒰.X (𝒰.idx x)
  let ι : Spec R ⟶ V := 𝒰.f (𝒰.idx x)
  have hx : x ∈ Set.range ι := 𝒰.covers x
  have hra : Set.range a ⊆ Set.range ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact hx
  have hrb : Set.range b ⊆ Set.range ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default, ← hpt]
    exact hx
  let a' := IsOpenImmersion.lift ι a hra
  let b' := IsOpenImmersion.lift ι b hrb
  have ha' : a' ≫ ι = a := IsOpenImmersion.lift_fac _ _ _
  have hb' : b' ≫ ι = b := IsOpenImmersion.lift_fac _ _ _
  suffices h : a' = b' by rw [← ha', ← hb', h]
  let φ := Spec.preimage a'
  let ψ := Spec.preimage b'
  let g := Spec.preimage (ι ≫ pV)
  have hφ : Spec.map φ = a' := Spec.map_preimage _
  have hψ : Spec.map ψ = b' := Spec.map_preimage _
  have hg : Spec.map g = ι ≫ pV := Spec.map_preimage _
  have hgφψ : g ≫ φ = g ≫ ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hφ, hψ, hg]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pV) ha').trans
      (hab.trans ((congrArg (· ≫ pV) hb').symm.trans (Category.assoc _ _ _))))
  have hEt : Etale (Spec.map g) := by
    rw [hg]
    infer_instance
  letI : Algebra Ω (R) := g.hom.toAlgebra
  have hEt' : Algebra.Etale Ω (R) := by
    rw [← RingHom.etale_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt
  letI : Algebra Ω K := (g ≫ φ).hom.toAlgebra
  let φ' : R →ₐ[Ω] K := { φ.hom with commutes' := fun _ ↦ rfl }
  have hψc : ∀ c : Ω, ψ.hom (algebraMap Ω R c) = algebraMap Ω K c := fun c ↦ by
    change ψ.hom (g.hom c) = (g ≫ φ).hom c
    rw [hgφψ]
    rfl
  let ψ' : R →ₐ[Ω] K := { ψ.hom with commutes' := hψc }
  have hpt' : a' (default : Spec (.of K)) = b' default := by
    apply ι.isOpenEmbedding.injective
    change (a' ≫ ι) default = (b' ≫ ι) default
    rw [ha', hb']
    exact hpt
  have hker : RingHom.ker φ' = RingHom.ker ψ' := by
    have hbot : (default : Spec (.of K)).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    have h1 : (a' default).asIdeal = RingHom.ker φ.hom := by
      rw [← hφ]
      change Ideal.comap φ.hom (default : Spec (.of K)).asIdeal = _
      rw [hbot, RingHom.ker_eq_comap_bot]
    have h2 : (b' default).asIdeal = RingHom.ker ψ.hom := by
      rw [← hψ]
      change Ideal.comap ψ.hom (default : Spec (.of K)).asIdeal = _
      rw [hbot, RingHom.ker_eq_comap_bot]
    change RingHom.ker φ.hom = RingHom.ker ψ.hom
    rw [← h1, ← h2, hpt']
  have := WeilConjectures.Etale.ProperBaseChange.algHom_ext_of_etale_of_isSepClosed φ' ψ' hker
  rw [← hφ, ← hψ]
  congr 1
  ext y
  exact DFunLike.congr_fun this y

section Fibre

end Fibre

end Unit

end WeilConjectures.Etale.ProperBaseChange

end


