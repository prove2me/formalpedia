-- Prove2me | Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
-- name    : WeilConjectures_HigherDirectImage_CurveExtSecHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:45.825152+00:00
-- url     : https://prove2.me/theorems/ff532f25-677a-5927-8c02-1699133b4ce0
-- title:
--   A section over the generic fibre of a smooth scheme extends over the base
-- statement:
--   In the setting of `HigherDirectImage_CurveExtSec` (with $R$ integrally closed, not necessarily noetherian), a section of the integral morphism $E\to X$ over the generic fibre extends uniquely to a section over $X$ (`exists_section_of_generic`), first locally on smooth affine charts (`exists_local_section`), then by gluing.
--
--   **Formalization Note.** Companion file of `WeilConjectures_HigherDirectImage_CurveExtSec`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Extension of sections of integral morphisms over normal schemes (EGA IV₂, §6.14); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveExtAlg
import Theorems.hex_53.hex_15.Thm_WeilConjectures_HigherDirectImage_Curve_mem_range_includeLeft_of_isIntegral
import Definitions.hex_40.hex_28.Def_WeilConjectures_HigherDirectImage_CurveExtSec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A section over the generic fibre of a smooth scheme extends over the base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

universe u

set_option backward.isDefEq.respectTransparency false

section Ring

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_section_of_isAffine (C : CommRingCat.{u}) [Algebra R C] [Algebra.Smooth R C]
    {V : Scheme.{u}} [IsAffine V] (q : V ⟶ Spec C) [IsIntegralHom q]
    (τ : Spec (.of (C ⊗[R] K)) ⟶ V) (hτ : τ ≫ q = Spec.map (inclK R K C)) :
    ∃ ρ : Spec C ⟶ V, ρ ≫ q = 𝟙 _ ∧ Spec.map (inclK R K C) ≫ ρ = τ := by
  set ψ : C ⟶ Γ(V, ⊤) := Spec.preimage (V.isoSpec.inv ≫ q)
  have hψ : Spec.map ψ = V.isoSpec.inv ≫ q := Spec.map_preimage _
  set θ : Γ(V, ⊤) ⟶ .of (C ⊗[R] K) := Spec.preimage (τ ≫ V.isoSpec.hom)
  have hθ : Spec.map θ = τ ≫ V.isoSpec.hom := Spec.map_preimage _
  have hψθ : ψ ≫ θ = inclK R K C := by
    apply Spec.map_injective
    rw [Spec.map_comp, hθ, hψ, Category.assoc, Iso.hom_inv_id_assoc, hτ]
  have hint : ψ.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hψ]; infer_instance
  have hmem : ∀ d, ∃ c : C, c ⊗ₜ[R] (1 : K) = θ d := fun d => by
    apply mem_range_includeLeft_of_isIntegral
    obtain ⟨P, hP, he⟩ := hint d
    refine ⟨P, hP, ?_⟩
    have := congrArg θ.hom he
    rw [map_zero, Polynomial.hom_eval₂] at this
    rw [← this, ← CommRingCat.hom_comp, hψθ]
    rfl
  let ι : C →+* C ⊗[R] K := Algebra.TensorProduct.includeLeftRingHom
  have hι : Function.Injective ι := includeLeft_injective_of_smooth (K := K) (C := C)
  let e : C ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  let θ' : Γ(V, ⊤) →+* ι.range := θ.hom.codRestrict ι.range (fun d => by
    obtain ⟨c, hc⟩ := hmem d
    exact ⟨c, hc⟩)
  let χ : Γ(V, ⊤) →+* C := e.symm.toRingHom.comp θ'
  have hχ : ∀ d, ι (χ d) = θ d := fun d => congrArg Subtype.val (e.apply_symm_apply (θ' d))
  have hχψ : ψ ≫ CommRingCat.ofHom χ = 𝟙 C := by
    ext c
    apply hι
    change ι (χ (ψ c)) = ι c
    rw [hχ]
    exact congrArg (fun g => g.hom c) hψθ
  have hχθ : CommRingCat.ofHom χ ≫ inclK R K C = θ := by
    ext d
    exact hχ d
  refine ⟨Spec.map (CommRingCat.ofHom χ) ≫ V.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hψ, ← Spec.map_comp, hχψ, Spec.map_id]
  · rw [← Category.assoc, ← Spec.map_comp, hχθ, hθ, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end Ring

section Scheme

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
  {E : Scheme.{u}} (p : E ⟶ X) [IsIntegralHom p]
  {Y : Scheme.{u}} (gY : Y ⟶ X) (cY : Y ⟶ Spec (.of K))
  (hY : IsPullback gY cY f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  (σ : Y ⟶ E) (hσ : σ ≫ p = gY)

omit [Smooth f] in
include hY hσ in

theorem exists_local_section (C : CommRingCat.{u}) [Algebra R C] [Algebra.Smooth R C]
    (u : Spec C ⟶ X) (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    ∃ t : Spec C ⟶ E, t ≫ p = u ∧ IsExt gY σ u t := by
  set b := Spec.map (inclK R K C)
  set c := Spec.map (CommRingCat.ofHom
    ((Algebra.TensorProduct.includeRight (R := R) (A := C) (B := K)).toRingHom : K →+* C ⊗[R] K))
  have hSq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R C K)
  have s : IsPullback c b (Spec.map (CommRingCat.ofHom (algebraMap R K))) (u ≫ f) := by
    rw [hu]; exact hSq.flip
  obtain ⟨a, hP⟩ : ∃ a, IsPullback a b gY u := ⟨_, IsPullback.of_right' s hY.flip⟩
  have : IsAffine (pullback p u) := isAffine_of_isAffineHom (pullback.snd p u)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_section_of_isAffine (K := K) C (pullback.snd p u)
    (pullback.lift (a ≫ σ) b (by rw [Category.assoc, hσ, hP.w])) (pullback.lift_snd _ _ _)
  refine ⟨ρ ≫ pullback.fst p u, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hρ1, Category.id_comp]
  · intro T α β hαβ
    calc β ≫ ρ ≫ pullback.fst p u = hP.lift α β hαβ ≫ (b ≫ ρ) ≫ pullback.fst p u := by
          simp only [← Category.assoc, hP.lift_snd]
      _ = α ≫ σ := by rw [hρ2, pullback.lift_fst, ← Category.assoc, hP.lift_fst]

include hY hσ in

theorem exists_section_of_generic_of_isIntegralHom :
    ∃ s : X ⟶ E, s ≫ p = 𝟙 X ∧ gY ≫ s = σ := by
  have := isReduced_of_smooth f
  let 𝒰 := X.affineOpenCover
  have key : ∀ i, ∃ t : Spec (𝒰.X i) ⟶ E, t ≫ p = 𝒰.f i ∧ IsExt gY σ (𝒰.f i) t := by
    intro i
    let _ : Algebra R (𝒰.X i) := (Spec.preimage (𝒰.f i ≫ f)).hom.toAlgebra
    have hφ : CommRingCat.ofHom (algebraMap R (𝒰.X i)) = Spec.preimage (𝒰.f i ≫ f) := rfl
    have : Algebra.Smooth R (𝒰.X i) := by
      rw [← RingHom.smooth_algebraMap]
      have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i)))) := by
        rw [hφ, Spec.map_preimage]; infer_instance
      exact HasRingHomProperty.Spec_iff.mp this
    exact exists_local_section f p gY cY hY σ hσ (𝒰.X i) (𝒰.f i) (by rw [hφ, Spec.map_preimage])
  choose t ht hext using key
  let 𝒱 := 𝒰.openCover
  have ht' : ∀ i, t i ≫ p = 𝒱.f i := ht
  have hext' : ∀ i, IsExt gY σ (𝒱.f i) (t i) := hext
  have hglue : ∀ i j, pullback.fst (𝒱.f i) (𝒱.f j) ≫ t i = pullback.snd (𝒱.f i) (𝒱.f j) ≫ t j := by
    intro i j
    have : IsReduced (𝒱.X i) := isReduced_of_isOpenImmersion (𝒱.f i)
    have : IsReduced (pullback (𝒱.f i) (𝒱.f j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (𝒱.f i) (𝒱.f j))
    refine eq_of_isExt f p gY cY hY σ (pullback.fst (𝒱.f i) (𝒱.f j) ≫ 𝒱.f i)
      (by rw [Category.assoc, ht']) (by rw [Category.assoc, ht', ← pullback.condition]) ?_ ?_
    · intro T α β hαβ
      rw [← Category.assoc]
      exact hext' i α _ (by rw [hαβ, Category.assoc])
    · intro T α β hαβ
      rw [← Category.assoc]
      exact hext' j α _ (by rw [hαβ, Category.assoc, pullback.condition])
  refine ⟨𝒱.glueMorphisms t hglue, ?_, ?_⟩
  · refine 𝒱.hom_ext _ _ (fun i => ?_)
    rw [Scheme.Cover.ι_glueMorphisms_assoc, Category.comp_id]
    exact ht' i
  · refine Scheme.Cover.hom_ext (𝒱.pullback₁ gY) _ _ (fun i => ?_)
    change pullback.fst gY (𝒱.f i) ≫ gY ≫ _ = pullback.fst gY (𝒱.f i) ≫ σ
    rw [pullback.condition_assoc, Scheme.Cover.ι_glueMorphisms]
    exact hext' i _ _ pullback.condition

end Scheme

theorem exists_section_of_generic {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
    {E : Scheme.{u}} (p : E ⟶ X) [IsFinite p] [AlgebraicGeometry.Etale p]
    {Y : Scheme.{u}} (gY : Y ⟶ X) (cY : Y ⟶ Spec (.of K))
    (hY : IsPullback gY cY f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (σ : Y ⟶ E) (hσ : σ ≫ p = gY) :
    ∃ s : X ⟶ E, s ≫ p = 𝟙 X :=
  ⟨_, (exists_section_of_generic_of_isIntegralHom f p gY cY hY σ hσ).choose_spec.1⟩

end WeilConjectures.HigherDirectImage.Curve


