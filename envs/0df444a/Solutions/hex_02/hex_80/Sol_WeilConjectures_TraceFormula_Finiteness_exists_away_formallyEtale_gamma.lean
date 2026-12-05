-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_formallyEtale_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:30.086576+00:00
-- url     : https://prove2.me/submissions/a2bbcbbb-e7ea-4706-897c-c0ed685e605e

import Mathlib
import Definitions.hex_d5.hex_02.Def_WeilConjectures_TraceFormula_FinitenessNormalGamma
import Theorems.hex_5b.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_etale_of_isReduced_algebraicClosure_tensor
import Theorems.hex_ca.hex_1c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_formallyEtale_away_of_fibre
import Theorems.hex_82.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_isField_atPrime_of_minimal
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_formallyEtale_gamma`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency false

universe u

/-- Global sections of a proper smooth scheme are generically étale -/
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {X : Scheme.{0}} (h : X ⟶ Spec (.of R)) [IsProper h] [Smooth h] :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop).hom.toAlgebra
    ∃ b : R, b ≠ 0 ∧ Algebra.FormallyEtale R (Localization.Away (algebraMap R Γ(X, ⊤) b)) := by
  let φ : CommRingCat.of R ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of R)).inv ≫ h.appTop
  let _ : Algebra R Γ(X, ⊤) := φ.hom.toAlgebra
  have : CompactSpace X := (quasiCompact_iff_compactSpace h).mp inferInstance
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated h
  have hfin : Module.Finite R Γ(X, ⊤) := by
    have h1 := finite_appTop_of_isProper_of_isNoetherianRing h
    have h2 : (Scheme.ΓSpecIso (.of R)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact h1.comp h2
  have : Algebra.FinitePresentation R Γ(X, ⊤) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hbot : (⊥ : Ideal R) ∈ minimalPrimes R := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    rfl
  let K := Localization.AtPrime (⊥ : Ideal R)
  let _ : Field K := (isField_atPrime_of_minimal ⊥ hbot).toField

  have hPO := isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat h K
  set gK := pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  set fK := pullback.fst h (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let _ : Algebra K Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ gK.appTop).hom.toAlgebra
  let _ : Algebra Γ(X, ⊤) Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    fK.appTop.hom.toAlgebra
  let _ : Algebra R Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    ((algebraMap K _).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R Γ(X, ⊤) Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ConcreteCategory.congr_hom hPO.w r
  have hAPO : Algebra.IsPushout R K Γ(X, ⊤)
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    CommRingCat.isPushout_iff_isPushout.1 hPO
  have : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, ⊤) (⊥ : Ideal R).primeCompl)
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    (Algebra.isLocalization_iff_isPushout (⊥ : Ideal R).primeCompl K).2 hAPO.symm

  have : CompactSpace ↥(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{0}) :=
    (quasiCompact_iff_compactSpace gK).mp inferInstance
  have : QuasiSeparatedSpace
      ↥(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{0}) :=
    quasiSeparatedSpace_of_quasiSeparated gK
  have hfinK : Module.Finite K Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) := by
    have h1 := finite_appTop_of_isProper_of_isNoetherianRing gK
    have h2 : (Scheme.ΓSpecIso (.of K)).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact h1.comp h2
  have hPO2 := isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat gK (AlgebraicClosure K)
  set gb := pullback.snd gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  set fb := pullback.fst gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
  let _ : Algebra (AlgebraicClosure K) Γ(pullback gK
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤) :=
    ((Scheme.ΓSpecIso (.of (AlgebraicClosure K))).inv ≫ gb.appTop).hom.toAlgebra
  let _ : Algebra Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤)
      Γ(pullback gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤) :=
    fb.appTop.hom.toAlgebra
  let _ : Algebra K Γ(pullback gK
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤) :=
    ((algebraMap (AlgebraicClosure K) _).comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) Γ(pullback gK
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤)
      Γ(pullback gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ConcreteCategory.congr_hom hPO2.w r
  have hAPO2 : Algebra.IsPushout K (AlgebraicClosure K)
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤)
      Γ(pullback gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤) :=
    CommRingCat.isPushout_iff_isPushout.1 hPO2
  have : IsReduced (pullback gK (Spec.map (CommRingCat.ofHom
      (algebraMap K (AlgebraicClosure K)))) : Scheme.{0}) := isReduced_of_smooth_of_field gb
  have : IsReduced (AlgebraicClosure K ⊗[K]
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤)) :=
    isReduced_of_injective (Algebra.IsPushout.equiv K (AlgebraicClosure K)
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤)
      Γ(pullback gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤)).toRingHom
      (Algebra.IsPushout.equiv K (AlgebraicClosure K)
      Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤)
      Γ(pullback gK (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))), ⊤)).injective
  have : Algebra.Etale K Γ(pullback h (Spec.map (CommRingCat.ofHom (algebraMap R K))), ⊤) :=
    etale_of_isReduced_algebraicClosure_tensor K _

  have hfib : ∀ (P : Ideal Γ(X, ⊤)) [P.IsPrime], P.comap (algebraMap R Γ(X, ⊤)) = ⊥ →
      Algebra.IsEtaleAt R P := fun P _ hP ↦
    isEtaleAt_of_isLocalization (A := Γ(pullback h (Spec.map (CommRingCat.ofHom
      (algebraMap R K))), ⊤)) (K := K) ⊥ P hP
  obtain ⟨b, hb, hfe, -⟩ := exists_formallyEtale_away_of_fibre (C := Γ(X, ⊤)) ⊥ hfib 1
    (by simp)
  exact ⟨b, by simpa using hb, hfe⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
