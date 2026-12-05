-- Prove2me | Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
-- name    : WeilConjectures_Etale_PicTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:41.156523+00:00
-- url     : https://prove2.me/theorems/333995f5-8ae7-5c56-835c-17bddf3ca141
-- title:
--   Transport of function fields, places and sections along an isomorphism of curves
-- statement:
--   Let $\theta:Y'\to Y$ be an isomorphism of integral schemes (universe $0$).
--   - Stalk maps of $\theta$ and the induced map of function fields are isomorphisms (instances); `psiFF θ`: the resulting isomorphism $K(Y)\cong K(Y')$, compatible with stalks, germs and, over compatible base fields $\rho:K\cong K'$, with the constants.
--   - Places of the function fields corresponding to local rings at $\theta(y')$ and $y'$ correspond (`transport_place_of_stalk`).
--   - `termU θ`: the morphism from the final étale object of $Y'$ to the base change of that of $Y$; `secT`: transport of global sections of the divisor-type sheaves `Dq`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology
import Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of function fields, places and sections along an isomorphism of curves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

/-- Stalk maps of an isomorphism are isomorphisms. Registered as an instance. -/
instance instIsIsoCommRingCatStalkMap (x : Y') : IsIso (θ.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 x

/-- The function field map of an isomorphism is an isomorphism. Registered as an instance. -/
instance instIsIsoCommRingCatThetaFF : IsIso (thetaFF θ) := by
  unfold thetaFF
  have : IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq (theta_generic θ))) :=
    inferInstanceAs (IsIso (Y.presheaf.stalkCongr (Inseparable.of_eq (theta_generic θ).symm)).hom)
  infer_instance

/-- The isomorphism of function fields induced by an isomorphism of integral schemes. -/
def psiFF : Y.functionField ≃+* Y'.functionField := (asIso (thetaFF θ)).commRingCatIsoToRingEquiv

lemma psiFF_apply (f : Y.functionField) : psiFF θ f = thetaFF θ f := rfl

lemma stalkToFF_thetaFF (y' : Y') :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (trivial : θ y' ∈ (⊤ : Set Y)))
        ≫ thetaFF θ =
      θ.stalkMap y' ≫ Y'.presheaf.stalkSpecializes
        ((genericPoint_spec Y').specializes (trivial : y' ∈ (⊤ : Set Y'))) := by
  unfold thetaFF
  rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
  exact Scheme.Hom.stalkSpecializes_stalkMap θ (genericPoint Y') y' _

lemma psiFF_stalk (y' : Y') (s : Y.presheaf.stalk (θ y')) :
    psiFF θ (algebraMap _ Y.functionField s) =
      algebraMap _ Y'.functionField (θ.stalkMap y' s) :=
  congrArg (fun φ ↦ φ.hom s) (stalkToFF_thetaFF θ y')

lemma germ_thetaFF :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ thetaFF θ =
      θ.appTop ≫ Y'.presheaf.germ ⊤ (genericPoint Y') trivial := by
  unfold thetaFF
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  rfl

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

include hθc in

lemma psiFF_base (a : K) :
    psiFF θ (AlgebraicCurve.baseToFunctionField c a) =
      AlgebraicCurve.baseToFunctionField c' (ρ a) := by
  have h1 := congrArg (fun φ ↦ φ.hom (c.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv a)))
    (germ_thetaFF θ)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  rw [psiFF_apply]
  refine h1.trans ?_
  change Y'.presheaf.germ ⊤ (genericPoint Y') trivial _ = Y'.presheaf.germ ⊤ (genericPoint Y') trivial _
  congr 1
  have h2 : ∀ x, θ.appTop (c.appTop x) = (θ ≫ c).appTop x := fun x ↦ by
    rw [Scheme.Hom.comp_appTop]; rfl
  have h3 := congrArg (fun φ ↦ φ.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ.toRingHom))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
  rw [h2, hθc, Scheme.Hom.comp_appTop]
  change c'.appTop.hom ((Spec.map (CommRingCat.ofHom ρ.toRingHom)).appTop.hom _) =
    c'.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K')).inv.hom (ρ a))
  rw [← h3]
  rfl

include hθc in

lemma transport_place_of_stalk (y' : Y') (z : Y) (hz : z = θ y') :
    letI := ffAlg c
    letI := ffAlg c'
    ∀ (v : AlgebraicCurve.Place K Y.functionField),
    (algebraMap (Y.presheaf.stalk z) Y.functionField).range = v.toValuationSubring.toSubring →
    ∀ (w : AlgebraicCurve.Place K' Y'.functionField),
    (algebraMap (Y'.presheaf.stalk y') Y'.functionField).range = w.toValuationSubring.toSubring →
    Curve.Place.transport ρ (psiFF θ) (psiFF_base θ c c' ρ hθc) v = w := by
  letI := ffAlg c
  letI := ffAlg c'
  subst hz
  intro v hv w hw
  apply AlgebraicCurve.Place.ext
  ext f
  rw [Curve.Place.transport_toValuationSubring, ValuationSubring.mem_comap]
  change (psiFF θ).symm f ∈ v.toValuationSubring.toSubring ↔ f ∈ w.toValuationSubring.toSubring
  rw [← hv, ← hw, RingHom.mem_range, RingHom.mem_range]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨θ.stalkMap y' s, ?_⟩
    rw [← psiFF_stalk, hs, RingEquiv.apply_symm_apply]
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (θ.stalkMap y')).2 t
    refine ⟨s, ?_⟩
    rw [← ht, ← psiFF_stalk, RingEquiv.symm_apply_apply]

/-- The map from the final étale object of `Y'` to the base change of the final object of `Y`. -/
def termU : termObj Y' ⟶ (smallEtaleBaseChange θ).obj (termObj Y) :=
  MorphismProperty.Over.homMk (pullback.lift θ (𝟙 Y')
    ((Category.comp_id θ).trans (Category.id_comp θ).symm))
    (pullback.lift_snd _ _ _) trivial

lemma termU_fst : (termU θ).left ≫ pullback.fst (termObj Y).hom θ = θ := pullback.lift_fst _ _ _

variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

/-- Transport of global sections along an isomorphism of curves. -/
def secT (x : ToType ((Dq c).obj.obj (op (termObj Y)))) : ToType ((Dq c').obj.obj (op (termObj Y'))) :=
  (Dq c').obj.map (termU θ).op ((betaD θ c c' ρ hθc).hom.app (op (termObj Y)) x)

lemma ptMap_termU (l : (etalePt (kPts c')).obj (termObj Y')) :
    (ptMap θ c c' ρ hθc (termObj Y) ((etalePt (kPts c')).map (termU θ) l)).1 = eK ρ ≫ l.1 ≫ θ := by
  change eK ρ ≫ (l.1 ≫ (termU θ).left) ≫ pullback.fst _ θ = _
  exact congrArg (eK ρ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (l.1 ≫ ·) (termU_fst θ)))

variable [IsAlgClosed K] [IsAlgClosed K'] [IsProper c] [IsProper c'] [CompactSpace Y]
  [CompactSpace Y']

end WeilConjectures.Etale


