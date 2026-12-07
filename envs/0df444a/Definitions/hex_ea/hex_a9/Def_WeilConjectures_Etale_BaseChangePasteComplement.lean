-- Prove2me | Definitions.hex_ea.hex_a9.Def_WeilConjectures_Etale_BaseChangePasteComplement
-- name    : WeilConjectures_Etale_BaseChangePasteComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:35.620515+00:00
-- url     : https://prove2.me/theorems/eaa99085-d298-56c5-8138-dff29dfacb26
-- title:
--   The base change morphism of a horizontally pasted cartesian square, and units of pullback–pushforward adjunctions under composition
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $f_*$, $f^*$ are pushforward and pullback.
--
--   - `Etale.pushComp_hom_app`, `Etale.pushComp_inv_app`: for $f\colon X\to Y$, $g\colon Y\to Z$, the sections over an étale $Z$-scheme $V$ of the isomorphism $(f\,;g)_*\cong g_*f_*$ and of its inverse, at a sheaf $H$ on $X$, are the restriction maps of $H$ along the canonical isomorphism $V\times_ZX\cong(V\times_ZY)\times_YX$ and its inverse.
--
--   Consider two cartesian squares placed side by side, with vertical maps $f''\colon Y''\to X''$, $f'\colon Y'\to X'$, $f\colon Y\to X$ and horizontal maps $g_1,g_2$ below, $g_1',g_2'$ above.
--
--   - `Etale.bcTauLeft_paste`: for a morphism $v\colon V\to X$, the comparison of iterated fibre products `bcTauLeft` of the pasted square is the composite of those of the two squares with the canonical isomorphisms of iterated fibre products.
--   - `Etale.bcTheta_paste`: the natural map `bcTheta` $\colon f_*(g_1'\,;g_2')_*\to(g_1\,;g_2)_*f''_*$ of the pasted square, at a sheaf $H$ on $Y''$, is the composite of `bcTheta` of the right square, the image under $g_{2*}$ of `bcTheta` of the left square, and the isomorphisms $(g_1'\,;g_2')_*\cong g_{2*}'g_{1*}'$, $(g_1\,;g_2)_*\cong g_{2*}g_{1*}$.
--   - `Etale.unit_pullbackComp`: for $p\colon A\to B$, $q\colon B\to C$ and a sheaf $c$ on $C$, the unit of $(q^*,q_*)$ followed by $q_*$ of the unit of $(p^*,p_*)$ and by $q_*p_*\cong(p\,;q)_*$ equals the unit of $((p\,;q)^*,(p\,;q)_*)$ followed by the map induced by $(p\,;q)^*\cong p^*q^*$.
--
--   **Formalization Note.** Schemes are in universe $0$. `bcTheta` is the map from which the base change morphism `bcMap` is obtained as a mate.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)


theorem _root_.WeilConjectures.Etale.pushComp_hom_app (H : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (V : (FiniteFields.Etale.SmallEtaleSite Z)ᵒᵖ) :
    ((FiniteFields.Etale.smallEtalePushforwardComp f g).hom.app H).hom.app V =
      H.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g).hom.app
        V.unop).op := rfl

theorem _root_.WeilConjectures.Etale.pushComp_inv_app (H : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (V : (FiniteFields.Etale.SmallEtaleSite Z)ᵒᵖ) :
    ((FiniteFields.Etale.smallEtalePushforwardComp f g).inv.app H).hom.app V =
      H.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g).inv.app
        V.unop).op := rfl

end

variable {X X' X'' Y Y' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

set_option linter.unusedSimpArgs false in

theorem _root_.WeilConjectures.Etale.bcTauLeft_paste {V : Scheme.{0}} (v : V ⟶ X) :
    WeilConjectures.Etale.bcTauLeft (h₁.paste_horiz h₂) v =
      pullback.lift (pullback.fst _ f'' ≫ (pullback.congrHom rfl rfl).hom ≫
          (pullbackLeftPullbackSndIso v g₂ g₁).inv) (pullback.snd _ f'') (by simp [pullback.condition]) ≫
        WeilConjectures.Etale.bcTauLeft h₁ (pullback.snd v g₂) ≫
        pullback.lift (pullback.fst _ g₁' ≫ WeilConjectures.Etale.bcTauLeft h₂ v) (pullback.snd _ g₁')
          (by rw [Category.assoc, WeilConjectures.Etale.bcTauLeft_snd, pullback.condition]) ≫
        (pullbackLeftPullbackSndIso (pullback.snd v f) g₂' g₁').hom ≫ (pullback.congrHom rfl rfl).hom := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]
    · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]
  · simp only [WeilConjectures.Etale.bcTauLeft, Category.assoc, Category.id_comp, pullback.congrHom_hom,
        pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
        pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
        pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
        pullbackLeftPullbackSndIso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
        Category.comp_id, pullbackLeftPullbackSndIso_hom_snd_assoc, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]

set_option linter.unusedSimpArgs false in

theorem _root_.WeilConjectures.Etale.bcTheta_paste (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y'') :
    (WeilConjectures.Etale.bcTheta (h₁.paste_horiz h₂)).app H =
      (FiniteFields.Etale.smallEtalePushforward f).map ((FiniteFields.Etale.smallEtalePushforwardComp g₁' g₂').inv.app H) ≫
        (WeilConjectures.Etale.bcTheta h₂).app ((FiniteFields.Etale.smallEtalePushforward g₁').obj H) ≫
        (FiniteFields.Etale.smallEtalePushforward g₂).map ((WeilConjectures.Etale.bcTheta h₁).app H) ≫
        (FiniteFields.Etale.smallEtalePushforwardComp g₁ g₂).hom.app ((FiniteFields.Etale.smallEtalePushforward f'').obj H) := by
  ext V : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, WeilConjectures.Etale.push_map_app, WeilConjectures.Etale.bcTheta_app,
    WeilConjectures.Etale.pushComp_hom_app, WeilConjectures.Etale.pushComp_inv_app]
  erw [WeilConjectures.Etale.bcTheta_app, WeilConjectures.Etale.bcTheta_app]
  change H.obj.map _ = H.obj.map _ ≫ H.obj.map _ ≫ H.obj.map _ ≫ H.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.Etale.bcTau, FiniteFields.Etale.smallEtaleBaseChange]
  dsimp only [id, Quiver.Hom.unop_op]
  simp only [MorphismProperty.Over.pullback_map_left, MorphismProperty.Over.pullbackComp_hom_app_left,
    MorphismProperty.Over.pullbackComp_inv_app_left]
  erw [Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  simp only [MorphismProperty.Over.pullback_map_left, MorphismProperty.Over.pullbackComp_hom_app_left,
    MorphismProperty.Over.pullbackComp_inv_app_left]
  change WeilConjectures.Etale.bcTauLeft (h₁.paste_horiz h₂) _ = _
  exact WeilConjectures.Etale.bcTauLeft_paste h₂ h₁ _

section

variable {A B C : Scheme.{0}} (p : A ⟶ B) (q : B ⟶ C)


theorem _root_.WeilConjectures.Etale.unit_pullbackComp (c : FiniteFields.Etale.SmallEtaleAbelianSheaf C) :
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction q).unit.app c ≫
      (FiniteFields.Etale.smallEtalePushforward q).map ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction p).unit.app
        ((FiniteFields.Etale.smallEtalePullback q).obj c)) ≫
      (FiniteFields.Etale.smallEtalePushforwardComp p q).hom.app _ =
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction (p ≫ q)).unit.app c ≫
      (FiniteFields.Etale.smallEtalePushforward (p ≫ q)).map ((FiniteFields.Etale.smallEtalePullbackComp p q).hom.app c) := by
  have k := unit_conjugateEquiv ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction q).comp
    (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction p)) (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction (p ≫ q))
    (FiniteFields.Etale.smallEtalePullbackComp p q).hom c
  have e : conjugateEquiv ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction q).comp
      (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction p)) (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction (p ≫ q))
      (FiniteFields.Etale.smallEtalePullbackComp p q).hom = (FiniteFields.Etale.smallEtalePushforwardComp p q).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [e, Adjunction.comp_unit_app, Category.assoc] at k
  exact k

end

end WeilConjectures.Etale

end


