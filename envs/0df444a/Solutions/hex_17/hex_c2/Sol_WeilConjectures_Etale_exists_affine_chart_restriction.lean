-- Prove2me | solution 1 for WeilConjectures.Etale.exists_affine_chart_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:34.747167+00:00
-- url     : https://prove2.me/submissions/cd00e7ec-01ea-4db4-b39d-a5cac0a5b81f

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_affine_chart_restriction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Restriction of a chart to an affine open neighbourhood is given by a good algebra map -/
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (d : ℕ) (x : X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (ιB : Spec (.of B) ⟶ X) (_ : IsOpenImmersion ιB),
      x ∈ Set.range ιB ∧ Algebra.FiniteType K B ∧
      ιB ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      ∀ (u : X ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u]
        [LocallyQuasiFinite u],
        u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f →
        ∃ h : MvPolynomial (Fin d) K →ₐ[K] B,
          ιB ≫ u = Spec.map (CommRingCat.ofHom h.toRingHom) ∧ ChartGood h := by
  let 𝒰 := X.affineOpenCover
  let ιB : Spec (.of (𝒰.X (𝒰.idx x))) ⟶ X := 𝒰.f (𝒰.idx x)
  let φ : CommRingCat.of K ⟶ CommRingCat.of (𝒰.X (𝒰.idx x)) := Spec.preimage (ιB ≫ f)
  let _ : Algebra K (𝒰.X (𝒰.idx x)) := φ.hom.toAlgebra
  have hfB : ιB ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (𝒰.X (𝒰.idx x)))) := by
    change ιB ≫ f = Spec.map (CommRingCat.ofHom φ.hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hFT : Algebra.FiniteType K (𝒰.X (𝒰.idx x)) := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (𝒰.X (𝒰.idx x))))) := by
      rw [← hfB]; infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact RingHom.finiteType_algebraMap.mp this
  refine ⟨𝒰.X (𝒰.idx x), inferInstance, inferInstance, ιB, inferInstance, 𝒰.covers x, hFT, hfB, ?_⟩
  intro u _ _ _ hu
  let ψ : CommRingCat.of (MvPolynomial (Fin d) K) ⟶ CommRingCat.of (𝒰.X (𝒰.idx x)) := Spec.preimage (ιB ≫ u)
  have hψ : ψ.hom.comp (algebraMap K (MvPolynomial (Fin d) K)) = algebraMap K (𝒰.X (𝒰.idx x)) := by
    have e : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)) ≫ ψ) =
        Spec.map (CommRingCat.ofHom (algebraMap K (𝒰.X (𝒰.idx x)))) := by
      rw [Spec.map_comp, Spec.map_preimage, Category.assoc, hu, hfB]
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp e)
  let h : MvPolynomial (Fin d) K →ₐ[K] 𝒰.X (𝒰.idx x) :=
    { ψ.hom with commutes' := fun r => by simpa using congrArg (· r) hψ }
  have e : Spec.map (CommRingCat.ofHom h.toRingHom) = ιB ≫ u := by
    change Spec.map (CommRingCat.ofHom ψ.hom) = ιB ≫ u
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  refine ⟨h, e.symm, ?_, ?_, ?_⟩ <;> rw [e] <;> infer_instance

end WeilConjectures.Etale

end
