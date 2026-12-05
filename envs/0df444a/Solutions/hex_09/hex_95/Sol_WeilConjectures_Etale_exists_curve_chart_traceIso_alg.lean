-- Prove2me | solution 1 for WeilConjectures.Etale.exists_curve_chart_traceIso_alg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:14:13.116255+00:00
-- url     : https://prove2.me/submissions/e22ae6fc-e341-4d39-993d-8951ad664954

import Mathlib
import Theorems.hex_c0.hex_48.Thm_AlgebraicGeometry_exists_smoothConnectedEtaleChart_of_isClosed_singleton
import Theorems.hex_a9.hex_5f.Thm_WeilConjectures_Etale_chartLineAt_isIso_of_connected_fibres
import Theorems.hex_30.hex_ef.Thm_WeilConjectures_Etale_exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_curve_chart_traceIso_alg`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private lemma q16v2_square {U V' : Scheme.{0}} (g : U ⟶ V') (D : V'.Opens) (hD : IsAffineOpen D)
    (V : U.Opens) (hV : IsAffineOpen V) (hVle : V ≤ g ⁻¹ᵁ D) :
    hV.isoSpec.hom ≫ Spec.map (g.appLE D V hVle) = g.resLE D V hVle ≫ hD.isoSpec.hom := by
  rw [← cancel_mono hD.isoSpec.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← cancel_mono D.ι, Scheme.Hom.resLE_comp_ι]
  simp only [Category.assoc]
  rw [IsAffineOpen.isoSpec_inv_ι,
    IsAffineOpen.SpecMap_appLE_fromSpec g hD hV hVle, ← IsAffineOpen.isoSpec_inv_ι hV, Category.assoc,
    Iso.hom_inv_id_assoc]

private lemma q16v2_gc {U V' : Scheme.{0}} (g : U ⟶ V') [GeometricallyIrreducible g] (D : V'.Opens)
    (V : U.Opens) (hVle : V ≤ g ⁻¹ᵁ D) (hsurjR : Function.Surjective (g.resLE D V hVle)) :
    GeometricallyConnected (g.resLE D V hVle) ∧ Surjective (g.resLE D V hVle) := by
  have : Surjective (U.homOfLE hVle ≫ g ∣_ D) := ⟨hsurjR⟩
  have : GeometricallyIrreducible (U.homOfLE hVle ≫ g ∣_ D) := inferInstance
  exact ⟨AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected (U.homOfLE hVle ≫ g ∣_ D),
    ⟨hsurjR⟩⟩

private lemma q16v2_fin {K : Type} [Field K] {S V' U : Scheme.{0}} (π : S ⟶ Spec (.of K))
    [LocallyOfFiniteType π] (h : V' ⟶ S) [LocallyOfFiniteType h] (g : U ⟶ V') [LocallyOfFiniteType g]
    (D : V'.Opens) (hD : IsAffineOpen D) (V : U.Opens) (hV : IsAffineOpen V) (hVle : V ≤ g ⁻¹ᵁ D) :
    ∃ (_ : Algebra K Γ(V', D)), Algebra.FiniteType K Γ(V', D) ∧ TopologicalSpace.NoetherianSpace V.toScheme ∧
      hD.isoSpec.inv ≫ D.ι ≫ h ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Γ(V', D))) := by
  let κB : K →+* Γ(V', D) := ((h ≫ π).appLE ⊤ D le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let algB : Algebra K Γ(V', D) := κB.toAlgebra
  have hftiso : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
  have hftB' : ((h ≫ π).appLE ⊤ D le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType (h ≫ π) inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨D, hD⟩ le_top
  have hftψ : (g.appLE D V hVle).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType g inferInstance ⟨D, hD⟩ ⟨V, hV⟩ hVle
  let : Algebra K Γ(U, V) := ((g.appLE D V hVle).hom.comp κB).toAlgebra
  have : Algebra.FiniteType K Γ(U, V) := hftψ.comp (hftB'.comp hftiso)
  have : IsNoetherianRing Γ(U, V) := Algebra.FiniteType.isNoetherianRing K _
  refine ⟨algB, hftB'.comp hftiso,
    (TopologicalSpace.noetherianSpace_iff_of_homeomorph hV.isoSpec.hom.homeomorph).mpr inferInstance, ?_⟩
  have hsq := IsAffineOpen.SpecMap_appLE_fromSpec (h ≫ π) (isAffineOpen_top (Spec (.of K))) hD le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at hsq
  rw [← Category.assoc, IsAffineOpen.isoSpec_inv_ι, ← hsq]
  rfl

private lemma q16v2_line (Bc : Type) [CommRing Bc] : SmoothOfRelativeDimension 1 (P1.ιU Bc ≫ P1.π Bc) := by
  rw [P1.ιU_π, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have h := MvPolynomial.isStandardSmoothOfRelativeDimension_natCard Bc PUnit.{1}
  rw [Nat.card_unique] at h
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Bc (Polynomial Bc) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (e := MvPolynomial.uniqueAlgEquiv Bc PUnit.{1})
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr this

private lemma q16v2_lqf {U' Y : Scheme.{0}} (u : U' ⟶ Y) [Etale u] : LocallyQuasiFinite u := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U₁ V₁ e₁
  have := u.etale_appLE U₁.2 V₁.2 e₁
  algebraize [(u.appLE U₁ V₁ e₁).hom]
  exact (inferInstance : Algebra.QuasiFinite Γ(Y, U₁) Γ(U', V₁))

private lemma q16v2_fib {K : Type} [Field K] {U' : Scheme.{0}} {Bc : Type} [CommRing Bc] [Algebra K Bc]
    (xB : U' ⟶ Spec (.of Bc)) [GeometricallyConnected xB] [Surjective xB] [UniversallyOpen xB]
    (φ : Bc →ₐ[K] K) :
    ConnectedSpace ↥(pullback xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0}) ∧
      Nonempty ↥(pullback xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0}) := by
  refine ⟨inferInstance, ?_⟩
  have hpt : Nonempty ↥(Spec (CommRingCat.of K)) := inferInstance
  obtain ⟨p, -⟩ := (pullback.snd xB (Spec.map (CommRingCat.ofHom φ.toRingHom))).surjective hpt.some
  exact ⟨p⟩

private lemma q16v2_assemble {K : Type} [Field K] [IsAlgClosed K] {X S U' D' : Scheme.{0}} (f : X ⟶ S)
    {Bc Ac : Type} [instB : CommRing Bc] [CommRing Ac] [algKB : Algebra K Bc] [ftKB : Algebra.FiniteType K Bc]
    [noethU : TopologicalSpace.NoetherianSpace U'] [affU : IsAffine U'] (eU : U' ≅ Spec (.of Ac)) (eD : D' ≅ Spec (.of Bc))
    (ρ : U' ⟶ D') [GeometricallyConnected ρ] [Surjective ρ] (ψ : Bc →+* Ac)
    (hψ : eU.hom ≫ Spec.map (CommRingCat.ofHom ψ) = ρ ≫ eD.hom) (P : Polynomial Bc →+* Ac)
    (hPet : P.Etale) (hPC : P.comp Polynomial.C = ψ) (toX₀ : U' ⟶ X) [etX : Etale toX₀] (toS₀ : D' ⟶ S)
    [Etale toS₀] (hcomm0 : toX₀ ≫ f = ρ ≫ toS₀) (y₀ : U') (x : X) (hy : toX₀ y₀ = x)
    (π : S ⟶ Spec (.of K)) (hπ : eD.inv ≫ toS₀ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Bc))) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (U : Scheme.{0}) (_ : IsAffine U) (_ : TopologicalSpace.NoetherianSpace U)
      (toX : U ⟶ X) (_ : Etale toX)
      (toS : Spec (.of B) ⟶ S) (_ : Etale toS) (xB : U ⟶ Spec (.of B))
      (_ : SmoothOfRelativeDimension 1 xB)
      (u : U ⟶ Spec (.of (Polynomial B))) (_ : Etale u) (_ : LocallyQuasiFinite u)
      (hu : u ≫ (P1.ιU B ≫ P1.π B) = xB) (y : U),
      toX y = x ∧ toX ≫ f = xB ≫ toS ∧ toS ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      (∀ φ : B →ₐ[K] K,
        ConnectedSpace ↥(pullback xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0}) ∧
          Nonempty ↥(pullback xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0})) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (a : Model u) [IsFinite a.p]
        (ha : LocallyProjective K a.p) (c : Model xB) (hc : LocallyProjective K c.p) (ν : ℕ),
        IsIso ((chartLineAt ℓ hℓ B u a ha hu c hc).app ν) := by

  classical
  have : Etale (Spec.map (CommRingCat.ofHom P)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hPet
  obtain ⟨u, hudef⟩ : ∃ u : U' ⟶ Spec (.of (Polynomial Bc)), eU.hom ≫ Spec.map (CommRingCat.ofHom P) = u :=
    ⟨_, rfl⟩
  have hu_et : Etale u := by rw [← hudef]; infer_instance
  have := q16v2_line Bc
  obtain ⟨xB, hxBdef⟩ : ∃ xB : U' ⟶ Spec (.of Bc), u ≫ (P1.ιU Bc ≫ P1.π Bc) = xB := ⟨_, rfl⟩
  have hxB1 : SmoothOfRelativeDimension 1 xB := by
    rw [← hxBdef]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (u ≫ (P1.ιU Bc ≫ P1.π Bc)))
  have hxBeq : xB = ρ ≫ eD.hom := by
    rw [← hxBdef, ← hudef, P1.ιU_π, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hPC, hψ]
  have hgcB : GeometricallyConnected xB := by
    have : MorphismProperty.RespectsIso (@GeometricallyConnected.{0}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [hxBeq]
    exact (MorphismProperty.cancel_right_of_respectsIso (@GeometricallyConnected.{0}) _ _).mpr inferInstance
  have hsurjB : Surjective xB := by
    rw [hxBeq]
    exact (MorphismProperty.cancel_right_of_respectsIso (@Surjective.{0}) _ _).mpr inferInstance
  have : UniversallyOpen xB := inferInstance
  have hfib := fun φ : Bc →ₐ[K] K => q16v2_fib (K := K) xB φ
  obtain ⟨toS', htoS'⟩ : ∃ toS' : Spec (.of Bc) ⟶ S, eD.inv ≫ toS₀ = toS' := ⟨_, rfl⟩
  have hetS : Etale toS' := by rw [← htoS']; infer_instance
  have hcomm : toX₀ ≫ f = xB ≫ toS' := by
    rw [← htoS', hcomm0, hxBeq, Category.assoc, Iso.hom_inv_id_assoc]
  have hu_lqf : LocallyQuasiFinite u := q16v2_lqf u
  refine ⟨Bc, instB, algKB, ftKB, U', affU, noethU, toX₀, etX, toS', hetS, xB, hxB1, u, hu_et, hu_lqf, hxBdef,
    y₀, hy, hcomm, by rw [← htoS', Category.assoc]; exact hπ, hfib, ?_⟩
  intro ℓ _ hℓ a _ ha c hc ν
  exact chartLineAt_isIso_of_connected_fibres ℓ hℓ Bc u a ha hxBdef hfib c hc ν

/-- Trace clause for smooth curves, with the algebra structure -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : S ⟶ Spec (.of K))
    [LocallyOfFiniteType π] (f : X ⟶ S) [SmoothOfRelativeDimension 1 f]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (U : Scheme.{0}) (_ : IsAffine U) (_ : TopologicalSpace.NoetherianSpace U)
      (toX : U ⟶ X) (_ : Etale toX)
      (toS : Spec (.of B) ⟶ S) (_ : Etale toS) (xB : U ⟶ Spec (.of B))
      (_ : SmoothOfRelativeDimension 1 xB)
      (u : U ⟶ Spec (.of (Polynomial B))) (_ : Etale u) (_ : LocallyQuasiFinite u)
      (hu : u ≫ (P1.ιU B ≫ P1.π B) = xB) (y : U),
      toX y = x ∧ toX ≫ f = xB ≫ toS ∧ toS ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K B)) ∧
      (∀ φ : B →ₐ[K] K,
        ConnectedSpace ↥(pullback xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0}) ∧
          Nonempty ↥(pullback xB (Spec.map (CommRingCat.ofHom φ.toRingHom)) : Scheme.{0})) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (a : Model u) [IsFinite a.p]
        (ha : LocallyProjective K a.p) (c : Model xB) (hc : LocallyProjective K c.p) (ν : ℕ),
        IsIso ((chartLineAt ℓ hℓ B u a ha hu c hc).app ν) := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨C, y, hy⟩ := AlgebraicGeometry.exists_smoothConnectedEtaleChart_of_isClosed_singleton π f x hx
  have := C.etale_toX
  have := C.etale_toS
  have := C.affine_U
  have := C.affine_V
  have := C.smooth_toV
  have := C.connected_fibers
  have : GeometricallyIntegral C.toV :=
    AlgebraicGeometry.geometricallyIntegral_of_smooth_of_geometricallyConnected _
  have hGI : GeometricallyIrreducible C.toV := inferInstance
  have h1 : SmoothOfRelativeDimension 1 (C.toV ≫ C.toS) := by
    rw [← C.commutes]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (C.toX ≫ f))
  obtain ⟨D, hD, V, hV, hVle, hyV, hsurjR, P, hPet, hPC⟩ := WeilConjectures.Etale.exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one C.toV C.toS h1 y
  obtain ⟨hgcR, hsR⟩ := q16v2_gc C.toV D V hVle hsurjR
  obtain ⟨algB, hftB, hnoeth, hπB⟩ := q16v2_fin π C.toS C.toV D hD V hV hVle
  have : IsAffine V.toScheme := hV
  have hcomm0 : (V.ι ≫ C.toX) ≫ f = C.toV.resLE D V hVle ≫ (D.ι ≫ C.toS) := by
    rw [Category.assoc, C.commutes, Scheme.Hom.resLE_comp_ι_assoc]
  have hψ : hV.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (C.toV.appLE D V hVle).hom) =
      C.toV.resLE D V hVle ≫ hD.isoSpec.hom := by
    rw [CommRingCat.ofHom_hom]
    exact q16v2_square C.toV D hD V hV hVle
  exact q16v2_assemble (Bc := Γ(C.V, D)) (Ac := Γ(C.U, V)) f hV.isoSpec hD.isoSpec
    (C.toV.resLE D V hVle) (C.toV.appLE D V hVle).hom hψ P hPet hPC (V.ι ≫ C.toX) (D.ι ≫ C.toS)
    hcomm0 ⟨y, hyV⟩ x hy π (by rw [Category.assoc]; exact hπB)

end WeilConjectures.Etale
end

end
