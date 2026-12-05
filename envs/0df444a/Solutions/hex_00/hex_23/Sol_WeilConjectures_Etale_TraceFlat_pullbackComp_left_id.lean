-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.pullbackComp_left_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:57.270162+00:00
-- url     : https://prove2.me/submissions/9b3dfc53-d450-4d38-8e4b-454ee0b6b1c1

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_a7.hex_37.Thm_WeilConjectures_Etale_TraceFlat_pullback_comp_id_comparison
import Theorems.hex_31.hex_be.Thm_WeilConjectures_Etale_smallEtalePushforwardId_hom_app_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.pullbackComp_left_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem pushforwardComp_left_id {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforwardComp (𝟙 X) f).hom ≫
      eqToHom (congrArg (fun a : X ⟶ Y ↦ PF a) (Category.id_comp f)) =
    (Functor.isoWhiskerRight (smallEtalePushforwardId X) (PF f) ≪≫
      Functor.leftUnitor (PF f)).hom := by
  ext G : 3
  ext : 1
  funext V
  let W : Y.Etale := V.unop
  change (((smallEtalePushforwardComp (𝟙 X) f).hom.app G) ≫
    (eqToHom (congrArg (fun a : X ⟶ Y ↦ PF a) (Category.id_comp f))).app G).hom.app (op W) =
    ((PF f).map ((smallEtalePushforwardId X).hom.app G)).hom.app (op W)
  rw [sheafHom_comp_app, smallEtalePushforwardComp_hom_app_app,
    smallEtalePushforward_eqToHom_app_app (Category.id_comp f) G W, smallEtalePushforward_map_app,
    smallEtalePushforwardId_hom_app_app, ← CategoryTheory.Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  apply MorphismProperty.Over.Hom.ext
  let a : pullback W.hom f ⟶ pullback W.hom (𝟙 X ≫ f) :=
    pullback.lift (pullback.fst W.hom f) (pullback.snd W.hom f)
      (by rw [Category.id_comp]; exact pullback.condition)
  let t : pullback W.hom (𝟙 X ≫ f) ⟶ pullback W.hom f :=
    pullback.lift (pullback.fst W.hom (𝟙 X ≫ f))
      (pullback.snd W.hom (𝟙 X ≫ f) ≫ 𝟙 X)
      (by rw [Category.assoc]; exact pullback.condition)
  let b : pullback W.hom (𝟙 X ≫ f) ⟶ pullback (pullback.snd W.hom f) (𝟙 X) :=
    pullback.lift t (pullback.snd W.hom (𝟙 X ≫ f)) (pullback.lift_snd _ _ _)
  let c : pullback W.hom f ⟶ pullback (pullback.snd W.hom f) (𝟙 X) :=
    pullback.lift (𝟙 _) (pullback.snd W.hom f) (by rw [Category.id_comp, Category.comp_id])
  change a ≫ b = c
  refine pullback_comp_id_comparison f W.hom a b c
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) ?_
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hb : b ≫ pullback.fst (pullback.snd W.hom f) (𝟙 X) = t := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m ↦ m ≫ pullback.fst W.hom f) hb).trans (pullback.lift_fst _ _ _))

set_option backward.isDefEq.respectTransparency.types false in
/-- The pullback composition isomorphism for an identity -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) :
    eqToHom (congrArg (fun a : X ⟶ Y ↦ PB a) (Category.id_comp f).symm) ≫
      (smallEtalePullbackComp (𝟙 X) f).hom =
    (Functor.isoWhiskerLeft (PB f) (smallEtalePullbackId X) ≪≫
      Functor.rightUnitor (PB f)).inv := by
  let e := Functor.isoWhiskerRight (smallEtalePushforwardId X) (PF f) ≪≫
    Functor.leftUnitor (PF f)
  have he : Adjunction.leftAdjointCompIso (adj f) (adj (𝟙 X)) (adj f) e =
      Functor.isoWhiskerLeft (PB f) (smallEtalePullbackId X) ≪≫
        Functor.rightUnitor (PB f) :=
    Adjunction.leftAdjointCompIso_comp_id (adj f) (adj (𝟙 X))
      e (smallEtalePushforwardId X) rfl
  rw [← he]
  apply (conjugateEquiv ((adj f).comp (adj (𝟙 X))) (adj f)).injective
  rw [← conjugateEquiv_comp _ (adj (𝟙 X ≫ f)) _,
    TraceFormula.Glue.pullbackComp_conj_hom, TraceFormula.Glue.eqToHom_conj (Category.id_comp f).symm,
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
  exact pushforwardComp_left_id f

end WeilConjectures.Etale.TraceFlat
end

end
