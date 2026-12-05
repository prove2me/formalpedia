-- Prove2me | Definitions.hex_4c.hex_06.Def_WeilConjectures_Etale_IntegralLimitPush
-- name    : WeilConjectures_Etale_IntegralLimitPush
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:47:10.010937+00:00
-- url     : https://prove2.me/theorems/4c067993-c754-59a3-8c83-a6b83b450abe
-- title:
--   Pushforward along an integral morphism: affine models and exactness instances
-- statement:
--   Let $f:Y\to X$ be an integral morphism of schemes (universe $u$).
--   - For $g:\operatorname{Spec}A\to X$, the fibre product $\operatorname{Spec}A\times_XY$ is $\operatorname{Spec}B$ for an integral ring map $A\to B$ (`exists_spec_model_integral`).
--   - $f_*$ on abelian étale sheaves is a right adjoint and additive (instances).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_f3.Def_WeilConjectures_Etale_FinitePushforwardExact
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_a1.hex_d1.Def_WeilConjectures_Etale_IntegralFilteredColimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along an integral morphism: affine models and exactness instances -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]

lemma exists_spec_model_integral {A : CommRingCat.{u}} (g : Spec A ⟶ X) :
    ∃ (B : CommRingCat.{u}) (ψ : A ⟶ B) (e : pullback g f ≅ Spec B),
      ψ.hom.IsIntegral ∧ e.hom ≫ Spec.map ψ = pullback.fst g f := by
  have : IsAffine (pullback g f) := isAffine_of_isAffineHom (pullback.fst g f)
  refine ⟨Γ(pullback g f, ⊤), (Scheme.ΓSpecIso A).inv ≫ (pullback.fst g f).appTop,
    (pullback g f).isoSpec, ?_, ?_⟩
  · have h1 : (pullback.fst g f).appTop.hom.IsIntegral :=
      (pullback.fst g f).isIntegral_app ⊤ (isAffineOpen_top _)
    rw [CommRingCat.hom_comp]
    exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm.surjective) h1
  · rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

/-- Pushforward along an integral morphism is a right adjoint. Registered as an instance. -/
instance pushforward_isRightAdjoint_integral : (smallEtalePushforward f).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint

/-- Pushforward along an integral morphism is additive. Registered as an instance. -/
instance pushforward_additive_integral : (smallEtalePushforward f).Additive :=
  leftExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [leftExactFunctor_iff]
    infer_instance)

end WeilConjectures.Etale


