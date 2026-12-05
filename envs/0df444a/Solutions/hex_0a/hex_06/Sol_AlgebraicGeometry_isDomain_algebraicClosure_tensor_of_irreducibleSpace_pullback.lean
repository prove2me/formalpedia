-- Prove2me | solution 1 for AlgebraicGeometry.isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:39.670164+00:00
-- url     : https://prove2.me/submissions/5f5ef723-5a96-4aba-8ec1-a872f7c3c9cd

import Mathlib
import Theorems.hex_9a.hex_07.Thm_Algebra_Smooth_isReduced_of_field

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

private lemma q16oib_irr_of_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace X] (g : X → Y) (hg : Continuous g) (hs : Function.Surjective g) :
    IrreducibleSpace Y := by
  have h := (IrreducibleSpace.isIrreducible_univ X).image g hg.continuousOn
  rw [Set.image_univ_of_surjective hs] at h
  exact (irreducibleSpace_def Y).mpr h

/-- Geometric integrality of sections over an affine open -/
theorem _root_.solution
    {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f]
    (hirr : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap R (AlgebraicClosure (FractionRing R)))))))
    (W : X.Opens) (hW : IsAffineOpen W) (hWne : (W : Set X).Nonempty)
    [Algebra R Γ(X, W)]
    (halg : algebraMap R Γ(X, W) = (f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom) :
    IsDomain (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W)) := by
  classical

  have hsm : (f.appLE ⊤ W le_top).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top
  have hiso : ((Scheme.ΓSpecIso (.of R)).inv.hom).Smooth :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)
  have : Algebra.Smooth R Γ(X, W) := by
    have h : (algebraMap R Γ(X, W)).Smooth := by
      rw [halg]
      exact RingHom.Smooth.comp hiso hsm
    exact RingHom.smooth_algebraMap.mp h

  have : Algebra.Smooth (AlgebraicClosure (FractionRing R))
      (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W)) := inferInstance
  have hred : _root_.IsReduced (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W)) :=
    Algebra.Smooth.isReduced_of_field (AlgebraicClosure (FractionRing R)) _

  have : Nonempty W := hWne.to_subtype
  have : Nontrivial Γ(X, W) := Scheme.component_nontrivial X W
  have hinjK : Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R))]
    exact (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)
  have hinc : Function.Injective (Algebra.TensorProduct.includeRight :
      Γ(X, W) →ₐ[R] AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W)) :=
    Algebra.TensorProduct.includeRight_injective hinjK
  have hnt : Nontrivial (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W)) :=
    nontrivial_of_ne _ _ (hinc.ne (one_ne_zero (α := Γ(X, W))))

  have hfromf : hW.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hW le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, halg]
    rfl
  let m := Spec.map (CommRingCat.ofHom (algebraMap R (AlgebraicClosure (FractionRing R))))
  let j := pullback.map m (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W)))) m f (𝟙 _) hW.fromSpec (𝟙 _)
    (by simp) (by rw [hfromf, Category.comp_id])
  have hirr' : IrreducibleSpace ↥(pullback m f) :=
    q16oib_irr_of_surj _ (pullbackSymmetry f m).hom.continuous
      (pullbackSymmetry f m).hom.homeomorph.surjective
  let e := pullbackSpecIso R (AlgebraicClosure (FractionRing R)) Γ(X, W)
  have hP : Nonempty ↥(pullback m (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))))) := by
    have : Nonempty (PrimeSpectrum (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W))) := inferInstance
    obtain ⟨q⟩ := this
    exact ⟨e.inv q⟩
  have hj := j.isOpenEmbedding
  have hrange : IsIrreducible (Set.range j) := by
    refine ⟨Set.range_nonempty _, ?_⟩
    exact (IrreducibleSpace.isIrreducible_univ _).2.open_subset hj.isOpen_range (Set.subset_univ _)
  have : IrreducibleSpace (Set.range j) := Subtype.irreducibleSpace hrange
  have hPirr : IrreducibleSpace ↥(pullback m (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))))) :=
    q16oib_irr_of_surj _ (hj.isEmbedding.toHomeomorph).symm.continuous
      (hj.isEmbedding.toHomeomorph).symm.surjective
  have hSirr : IrreducibleSpace (PrimeSpectrum (AlgebraicClosure (FractionRing R) ⊗[R] Γ(X, W))) :=
    q16oib_irr_of_surj _ e.hom.continuous e.hom.homeomorph.surjective
  have hnil := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hSirr
  rw [nilradical_eq_zero] at hnil
  exact IsDomain.of_bot_isPrime _

end
