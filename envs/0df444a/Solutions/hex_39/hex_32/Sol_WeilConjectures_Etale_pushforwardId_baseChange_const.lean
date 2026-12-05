-- Prove2me | solution 1 for WeilConjectures.Etale.pushforwardId_baseChange_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:39.64396+00:00
-- url     : https://prove2.me/submissions/815d31dc-6b30-403c-91c7-32e68c6b9b39

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Theorems.hex_31.hex_be.Thm_WeilConjectures_Etale_smallEtalePushforwardId_hom_app_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pushforwardId_baseChange_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.Etale.BC7pk3

private theorem site_square {S S' : Scheme.{0}} {u : S' ⟶ S} (H : IsPullback u (𝟙 S') (𝟙 S) u)
    (W : S.Etale) :
    pullback.lift (𝟙 (pullback W.hom u)) (pullback.snd W.hom u) (by simp) ≫ bcTauLeft H W.hom =
      pullback.lift (pullback.fst W.hom u ≫ pullback.lift (𝟙 W.left) W.hom (by simp))
        (pullback.snd W.hom u) (by simp only [Category.assoc, pullback.lift_snd]; exact pullback.condition) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc,
        pullback.lift_snd, bcTauLeft_fst_fst, bcTauLeft_fst_fst_assoc, bcTauLeft_fst_snd,
        bcTauLeft_fst_snd_assoc, bcTauLeft_snd, bcTauLeft_snd_assoc, Category.id_comp, Category.comp_id]
      exact (Category.comp_id _).symm
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc,
        pullback.lift_snd, bcTauLeft_fst_fst, bcTauLeft_fst_fst_assoc, bcTauLeft_fst_snd,
        bcTauLeft_fst_snd_assoc, bcTauLeft_snd, bcTauLeft_snd_assoc, Category.id_comp, Category.comp_id]
      exact pullback.condition.symm
  · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc,
        pullback.lift_snd, bcTauLeft_fst_fst, bcTauLeft_fst_fst_assoc, bcTauLeft_fst_snd,
        bcTauLeft_fst_snd_assoc, bcTauLeft_snd, bcTauLeft_snd_assoc, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem bcTheta_id_square {S S' : Scheme.{0}} {u : S' ⟶ S}
    (H : IsPullback u (𝟙 S') (𝟙 S) u) (Y : SmallEtaleAbelianSheaf S') :
    (bcTheta H).app Y ≫ (smallEtalePushforward u).map ((smallEtalePushforwardId S').hom.app Y) =
      (smallEtalePushforwardId S).hom.app ((smallEtalePushforward u).obj Y) := by
  ext : 1
  ext : 1
  funext V
  let W : S.Etale := V.unop
  change ((bcTheta H).app Y).hom.app (op W) ≫
      ((smallEtalePushforward u).map ((smallEtalePushforwardId S').hom.app Y)).hom.app (op W) =
    ((smallEtalePushforwardId S).hom.app ((smallEtalePushforward u).obj Y)).hom.app (op W)
  rw [bcTheta_app, smallEtalePushforward_map_app, smallEtalePushforwardId_hom_app_app,
    smallEtalePushforwardId_hom_app_app]
  change Y.obj.map _ ≫ Y.obj.map _ = Y.obj.map ((smallEtaleBaseChange u).map _).op
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  rw [unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  apply MorphismProperty.Over.Hom.ext
  exact site_square H W

private theorem core_abstract {𝒟 : Type*} [Category* 𝒟]
    {a b b2 c d x : 𝒟} {η1 : a ⟶ b} {ULm : b ⟶ b2} {pG : a ⟶ x} {ηG : x ⟶ b2}
    {Fη : a ⟶ c} {θ : c ⟶ d} {Ubc : b ⟶ d} {Upi : d ⟶ b2} {pU : c ⟶ b2}
    (hη : pG ≫ ηG = η1 ≫ ULm) (hT : Fη ≫ θ = η1 ≫ Ubc) (hθ : θ ≫ Upi = pU)
    (hP : Fη ≫ pU = pG ≫ ηG) :
    η1 ≫ ULm = η1 ≫ Ubc ≫ Upi := by
  rw [← hη, ← reassoc_of% hT, hθ, hP]

set_option backward.isDefEq.respectTransparency.types false in

private theorem bcMap_id_square {S S' : Scheme.{0}} {u : S' ⟶ S}
    (H : IsPullback u (𝟙 S') (𝟙 S) u) (G : SmallEtaleAbelianSheaf S) :
    (smallEtalePullback u).map ((smallEtalePushforwardId S).hom.app G) =
      (bcMap H).app G ≫ (smallEtalePushforwardId S').hom.app ((smallEtalePullback u).obj G) := by
  apply ((smallEtalePullbackPushforwardAdjunction u).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have hη : (smallEtalePushforwardId S).hom.app G ≫
      (smallEtalePullbackPushforwardAdjunction u).unit.app G =
        (smallEtalePullbackPushforwardAdjunction u).unit.app ((smallEtalePushforward (𝟙 S)).obj G) ≫
          (smallEtalePushforward u).map
            ((smallEtalePullback u).map ((smallEtalePushforwardId S).hom.app G)) :=
    (smallEtalePullbackPushforwardAdjunction u).unit.naturality ((smallEtalePushforwardId S).hom.app G)
  have hT := bcMap_transpose H G
  have hθ := bcTheta_id_square H ((smallEtalePullback u).obj G)
  have hP : (smallEtalePushforward (𝟙 S)).map ((smallEtalePullbackPushforwardAdjunction u).unit.app G) ≫
      (smallEtalePushforwardId S).hom.app
        ((smallEtalePushforward u).obj ((smallEtalePullback u).obj G)) =
        (smallEtalePushforwardId S).hom.app G ≫ (smallEtalePullbackPushforwardAdjunction u).unit.app G :=
    (smallEtalePushforwardId S).hom.naturality ((smallEtalePullbackPushforwardAdjunction u).unit.app G)
  exact core_abstract hη hT hθ hP

end WeilConjectures.Etale.BC7pk3

namespace WeilConjectures.Etale

open BC7pk3

set_option backward.isDefEq.respectTransparency.types false in

/-- Base change for an identity map on constant sheaves -/
theorem _root_.solution {S S' : Scheme.{0}} (f : S ⟶ S) (f' : S' ⟶ S')
    (hf : f = 𝟙 S) (hf' : f' = 𝟙 S') {u v : S' ⟶ S} (H : IsPullback u f' f v) (L : Ab.{1}) :
    (smallEtalePullback v).map
        ((eqToIso (congrArg (fun g => smallEtalePushforward g) hf)).hom.app (const S L) ≫
          (smallEtalePushforwardId S).hom.app (const S L)) ≫ (constIso v L).hom =
      (bcMap H).app (const S L) ≫ (smallEtalePushforward f').map (constIso u L).hom ≫
        (eqToIso (congrArg (fun g => smallEtalePushforward g) hf')).hom.app (const S' L) ≫
          (smallEtalePushforwardId S').hom.app (const S' L) := by
  subst hf hf'
  have huv : u = v := by simpa using H.w
  subst huv
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  rw [bcMap_id_square H, Category.assoc]
  congr 1
  exact ((smallEtalePushforwardId S').hom.naturality (constIso u L).hom).symm

end WeilConjectures.Etale
end

end
