-- Prove2me | Definitions.hex_40.hex_28.Def_WeilConjectures_HigherDirectImage_CurveExtSec
-- name    : WeilConjectures_HigherDirectImage_CurveExtSec
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:15.1965+00:00
-- url     : https://prove2.me/theorems/4028ab6e-62f6-59c9-8ab5-43d3bf41b237
-- title:
--   Extensions of sections from the generic fibre: definitions
-- statement:
--   Let $R$ be an integrally closed domain with fraction field $K$, $f:X\to\operatorname{Spec}R$ smooth and $p:E\to X$ integral, with generic fibre $Y=X\times_RK$ and a section $\sigma$ of $E$ over $Y$. `IsExt w t` says that $t:W\to E$ over $w:W\to X$ extends $\sigma$ on the generic fibre. Two extensions over a flat reduced $W$ agree (`eq_of_isExt`); $X$ is reduced (`isReduced_of_smooth`); $\operatorname{Spec}$ of an injective ring map is scheme-theoretically dominant.
-- source:
--   Extension of sections of integral morphisms over normal schemes (EGA IV₂, §6.14; normality of smooth schemes over normal bases); formulation of this project; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_2c.Def_WeilConjectures_HigherDirectImage_CurveExtAlg
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extensions of sections from the generic fibre: definitions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

universe u

set_option backward.isDefEq.respectTransparency false

theorem isSchemeTheoreticallyDominant_SpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Injective φ) : IsSchemeTheoreticallyDominant (Spec.map φ) := by
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine]
  have : RingHom.ker (Spec.map φ).appTop.hom = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 := congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, hx, map_zero] at h1
    have h2 : (Scheme.ΓSpecIso A).hom x = 0 := hφ (by rw [← h1, map_zero])
    have h3 := congrArg (fun y => (Scheme.ΓSpecIso A).inv y) h2
    simp only [Iso.hom_inv_id_apply, map_zero] at h3
    simp [h3]
  rw [this]
  exact (Scheme.IdealSheafData.equivOfIsAffine_symm_apply (X := Spec A) ⊥).symm.trans (map_bot _)

section Ring

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

abbrev inclK (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K] (C : CommRingCat.{u}) [Algebra R C] :
    C ⟶ CommRingCat.of (C ⊗[R] K) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom

end Ring

section Scheme

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
  {E : Scheme.{u}} (p : E ⟶ X) [IsIntegralHom p]
  {Y : Scheme.{u}} (gY : Y ⟶ X) (cY : Y ⟶ Spec (.of K))
  (hY : IsPullback gY cY f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  (σ : Y ⟶ E) (hσ : σ ≫ p = gY)

def IsExt {W : Scheme.{u}} (w : W ⟶ X) (t : W ⟶ E) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (α : T ⟶ Y) (β : T ⟶ W), α ≫ gY = β ≫ w → β ≫ t = α ≫ σ

omit [IsDomain R] [IsIntegrallyClosed R] in
include hY in

theorem eq_of_isExt {W : Scheme.{u}} (w : W ⟶ X) [Flat w] [IsReduced W] {t t' : W ⟶ E}
    (ht : t ≫ p = w) (ht' : t' ≫ p = w) (h : IsExt gY σ w t) (h' : IsExt gY σ w t') :
    t = t' := by
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    isSchemeTheoreticallyDominant_SpecMap _ (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant gY := IsSchemeTheoreticallyDominant.of_isPullback hY.flip
  have : QuasiCompact gY := MorphismProperty.of_isPullback hY.flip inferInstance
  exact ext_of_isDominant_of_isSeparated p (ht.trans ht'.symm) (pullback.snd gY w)
    ((h _ _ pullback.condition).trans (h' _ _ pullback.condition).symm)

include f in

theorem isReduced_of_smooth : IsReduced X := by
  let e : Γ(Spec (.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (.of R), ⊤) := MulEquiv.isDomain R e.toMulEquiv
  have : IsIntegrallyClosed Γ(Spec (.of R), ⊤) := IsIntegrallyClosed.of_equiv e.symm
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f x).1
    infer_instance
  exact isReduced_of_isReduced_stalk X

end Scheme

end WeilConjectures.HigherDirectImage.Curve


