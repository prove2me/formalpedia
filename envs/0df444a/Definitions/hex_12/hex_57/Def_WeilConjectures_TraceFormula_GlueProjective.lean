-- Prove2me | Definitions.hex_12.hex_57.Def_WeilConjectures_TraceFormula_GlueProjective
-- name    : WeilConjectures_TraceFormula_GlueProjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:53.867432+00:00
-- url     : https://prove2.me/theorems/1257ac7c-2d14-57fa-8f67-018db8adaf25
-- title:
--   Projective lines over a ring and projectivity
-- statement:
--   $\mathbb A^0_\kappa\to\operatorname{Spec}\kappa$ is projective; the projective line `P1 A` over a ring $A$ is the projective space of dimension 1 over $A$ (`P1IsoPS`); and for $A$ of finite type over a field $K$, $\mathbb P^1_A\to\operatorname{Spec}A$ is locally projective over $K$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projective lines over a ring and projectivity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem isProjectiveOver_affToSpec_zero (κ : Type) [Field κ] :
    WeilConjectures.IsProjectiveOver κ (𝔸(Fin 0; Spec (.of κ)) ↘ Spec (.of κ)) := by
  have h : projectiveSpace.toSpec κ 0 = ProjSpace.π κ 0 := by
    exact PN.toSpec_eq_π κ 0
  have : IsIso (projectiveSpace.toSpec κ 0) := by rw [h]; infer_instance
  refine ⟨0, (𝔸(Fin 0; Spec (.of κ)) ↘ Spec (.of κ)) ≫ inv (projectiveSpace.toSpec κ 0),
    inferInstance, ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma isPullback_PS_P1 (A : Type) [CommRing A] :
    IsPullback (ProjSpace.map (ULift.{0} ℤ) A 1 ≫ eP1.inv) (ProjSpace.π A 1)
      (P1.π (ULift.{0} ℤ)) (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) A))) := by
  refine (ProjSpace.isPullback_map (ULift.{0} ℤ) A 1).of_iso (Iso.refl _) eP1.symm (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact SZ_hom_ext _ _
  · exact SZ_hom_ext _ _

/-- The projective line over `A` is the projective space of dimension 1 over `A`. -/
def P1IsoPS (A : Type) [CommRing A] : P1 A ≅ PS A 1 :=
  (P1.isPullback_bcMap (ULift.{0} ℤ) A).isoIsPullback _ _ (isPullback_PS_P1 A)

lemma P1IsoPS_hom_π (A : Type) [CommRing A] :
    (P1IsoPS A).hom ≫ ProjSpace.π A 1 = P1.π A :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

theorem locallyProjective_P1_π_comp (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {X : Scheme.{0}} (e : Spec (.of A) ≅ X) :
    LocallyProjective K (P1.π A ≫ e.hom) := by
  intro x
  refine ⟨A, inferInstance, inferInstance, inferInstance, e.hom, inferInstance, 1,
    pullback.snd e.hom (P1.π A ≫ e.hom) ≫ (P1IsoPS A).hom, inferInstance,
    ⟨e.inv x, Scheme.inv_hom_apply e x⟩, ?_⟩
  rw [← cancel_mono e.hom, pullback.condition, PN.toSpec_eq_π, Category.assoc, Category.assoc,
    reassoc_of% (P1IsoPS_hom_π A)]

end WeilConjectures.TraceFormula.Glue


