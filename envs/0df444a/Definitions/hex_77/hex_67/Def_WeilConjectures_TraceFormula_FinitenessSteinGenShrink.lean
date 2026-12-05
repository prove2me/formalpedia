-- Prove2me | Definitions.hex_77.hex_67.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrink
-- name    : WeilConjectures_TraceFormula_FinitenessSteinGenShrink
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:28.036836+00:00
-- url     : https://prove2.me/theorems/7767e959-4edb-5cd6-bf14-05e2b80de6f9
-- title:
--   Étaleness of global sections after localization
-- statement:
--   Formal étaleness of global sections is preserved by localization and by base change along $D(r)$, and transported along isomorphisms (`formallyEtale_of_isLocalization_away`, `etale_gamma_pullback_away`, `etale_gamma_of_iso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_02.Def_WeilConjectures_TraceFormula_FinitenessNormalGamma
import Definitions.hex_eb.hex_43.Def_WeilConjectures_TraceFormula_FinitenessSteinGenIntegral
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étaleness of global sections after localization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

theorem formallyEtale_of_isLocalization_away {R S Γ Γ' : Type} [CommRing R] [CommRing S]
    [CommRing Γ] [CommRing Γ'] [Algebra R S] [Algebra R Γ] [Algebra S Γ'] [Algebra R Γ']
    [Algebra Γ Γ'] [IsScalarTower R S Γ'] [IsScalarTower R Γ Γ'] (r : R)
    [IsLocalization.Away r S]
    (hloc : IsLocalization (Algebra.algebraMapSubmonoid Γ (Submonoid.powers r)) Γ') (b : R)
    (hb : Algebra.FormallyEtale R (Localization.Away (algebraMap R Γ b)))
    (hu : IsUnit (algebraMap R S b)) : Algebra.FormallyEtale S Γ' := by
  let bΓ := algebraMap R Γ b
  have hbu : IsUnit (algebraMap Γ Γ' bΓ) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S Γ']
    exact hu.map _
  let M := Algebra.algebraMapSubmonoid Γ (Submonoid.powers r)
  let N := Submonoid.powers bΓ ⊔ M
  have hN : IsLocalization N Γ' := by
    refine IsLocalization.of_le M N le_sup_right fun x hx ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submonoid.mem_sup.mp hx
    rw [map_mul]
    refine IsUnit.mul ?_ (IsLocalization.map_units Γ' (⟨z, hz⟩ : M))
    obtain ⟨n, rfl⟩ := hy
    rw [map_pow]
    exact hbu.pow n
  have hle : Submonoid.powers bΓ ≤ N := le_sup_left
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away bΓ) Γ'
    (Submonoid.powers bΓ) N hle
  have : IsScalarTower Γ (Localization.Away bΓ) Γ' :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away bΓ) Γ' _ _ hle
  have : IsLocalization (N.map (algebraMap Γ (Localization.Away bΓ))) Γ' :=
    IsLocalization.isLocalization_of_submonoid_le (Localization.Away bΓ) Γ' _ _ hle
  have : Algebra.FormallyEtale (Localization.Away bΓ) Γ' :=
    Algebra.FormallyEtale.of_isLocalization (N.map (algebraMap Γ (Localization.Away bΓ)))
  have : IsScalarTower R (Localization.Away bΓ) Γ' := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [IsScalarTower.algebraMap_eq R Γ (Localization.Away bΓ), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq Γ (Localization.Away bΓ) Γ', ← IsScalarTower.algebraMap_eq]
  have : Algebra.FormallyEtale R Γ' := Algebra.FormallyEtale.comp R (Localization.Away bΓ) Γ'
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  exact Algebra.FormallyEtale.of_restrictScalars (R := R)

set_option maxHeartbeats 1600000 in

theorem etale_gamma_pullback_away {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{0}} (h : X ⟶ Spec (.of R)) [IsProper h] [Smooth h] (r b : R)
    (hb : letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop).hom.toAlgebra
      Algebra.FormallyEtale R (Localization.Away (algebraMap R Γ(X, ⊤) b)))
    (hu : IsUnit (algebraMap R (Localization.Away r) b)) :
    letI := ((Scheme.ΓSpecIso (.of (Localization.Away r))).inv ≫
      (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).appTop
        ).hom.toAlgebra
    Algebra.Etale (Localization.Away r)
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))), ⊤) := by
  let S := Localization.Away r
  let φ : CommRingCat.of R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop
  let _ : Algebra R Γ(X, ⊤) := φ.hom.toAlgebra
  have : CompactSpace X := (quasiCompact_iff_compactSpace h).mp inferInstance
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated h
  have hPO := isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat h S
  set gS := pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  set fS := pullback.fst h (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  let P := pullback h (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  let _ : Algebra S Γ(P, ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ gS.appTop).hom.toAlgebra
  let _ : Algebra Γ(X, ⊤) Γ(P, ⊤) := fS.appTop.hom.toAlgebra
  let _ : Algebra R Γ(P, ⊤) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S Γ(P, ⊤) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Γ(X, ⊤) Γ(P, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ConcreteCategory.congr_hom hPO.w r
  have hAPO : Algebra.IsPushout R S Γ(X, ⊤) Γ(P, ⊤) := CommRingCat.isPushout_iff_isPushout.1 hPO
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, ⊤) (Submonoid.powers r)) Γ(P, ⊤) :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers r) S).2 hAPO.symm
  have : Algebra.FormallyEtale S Γ(P, ⊤) :=
    formallyEtale_of_isLocalization_away r hloc b hb hu

  have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers r) S inferInstance
  have : CompactSpace P := (quasiCompact_iff_compactSpace gS).mp inferInstance
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated gS
  have hfin : Module.Finite S Γ(P, ⊤) := by
    have h1 := finite_appTop_of_isProper_of_isNoetherianRing gS
    have h2 : (Scheme.ΓSpecIso (.of S)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact h1.comp h2
  have : Algebra.FinitePresentation S Γ(P, ⊤) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

theorem etale_gamma_of_iso {S : Type} [CommRing S] {X Y : Scheme.{0}} (e : X ≅ Y)
    (h : Y ⟶ Spec (.of S))
    (hY : letI := ((Scheme.ΓSpecIso (.of S)).inv ≫ h.appTop).hom.toAlgebra
      Algebra.Etale S Γ(Y, ⊤)) :
    letI := ((Scheme.ΓSpecIso (.of S)).inv ≫ (e.hom ≫ h).appTop).hom.toAlgebra
    Algebra.Etale S Γ(X, ⊤) := by
  let _ : Algebra S Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ h.appTop).hom.toAlgebra
  let _ : Algebra S Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ (e.hom ≫ h).appTop).hom.toAlgebra
  let ρ : Γ(Y, ⊤) ≃+* Γ(X, ⊤) := (Scheme.Γ.mapIso e.op).commRingCatIsoToRingEquiv
  let ε : Γ(Y, ⊤) ≃ₐ[S] Γ(X, ⊤) := AlgEquiv.ofRingEquiv (f := ρ) fun s ↦ by
    change e.hom.appTop (h.appTop _) = (e.hom ≫ h).appTop _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact Algebra.Etale.of_equiv ε

section Shrink

variable {K : Type} [Field K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

end Shrink

end WeilConjectures.TraceFormula.Finiteness


