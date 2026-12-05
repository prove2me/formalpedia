-- Prove2me | Definitions.hex_4c.hex_7f.Def_WeilConjectures_HigherDirectImage_CurveMVRes
-- name    : WeilConjectures_HigherDirectImage_CurveMVRes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:05.604366+00:00
-- url     : https://prove2.me/theorems/4c7f095f-c89b-53b0-99f6-e6f41337fbd8
-- title:
--   Restriction of $\delta_{MV}(t)$
-- statement:
--   For a Zariski cover $X=U\cup V$, the Mayer–Vietoris sequence $0\to\mathbb Z[U\cap V]\to\mathbb Z[U]\oplus\mathbb Z[V]\to\mathbb Z[X]\to0$ of free sheaves on $X_{\text{ét}}$ gives a boundary $\delta_{MV}$; for a unit $t$ on $U\cap V$, $\delta_{MV}(t)\in H^1(X,\mathbb G_m)$ (Lean `mvGmExt`, `mvGmClass`). For $g:Y\to X$ the file introduces `bcOpenHom`, `mvInterMap`: $g^{-1}U\cap g^{-1}V\to U\cap V$ and `bcInterHom`, and proves the compatibilities used to compute the restriction of $\delta_{MV}(t)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.1 (tag 0A50), Mayer–Vietoris, p. 73. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 50.2 (tag 0EYK), relative Mayer–Vietoris, p. 73. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of $\delta_{MV}(t)$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

/-- The map `g⁻¹U → U ×_X Y` in the small étale site. -/
def bcOpenHom (U : X.Opens) :
    opensEt (g ⁻¹ᵁ U) ⟶ (smallEtaleBaseChange g).obj (opensEt U) :=
  MorphismProperty.Over.homMk (pullback.lift (g ∣_ U) (g ⁻¹ᵁ U).ι (morphismRestrict_ι g U))
    (pullback.lift_snd _ _ _) trivial

variable (U V : X.Opens)

lemma isPullback_mvInter :
    IsPullback (mvInterToU U V) (mvInterToV U V) U.ι V.ι :=
  (etaleInter_isPullback (opensEt U) (opensEt V)).map
    (Scheme.Etale.forget X ⋙ Over.forget X)

lemma mvInter_cond :
    (mvInterToU (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ≫ g ∣_ U) ≫ U.ι =
      (mvInterToV (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ≫ g ∣_ V) ≫ V.ι := by
  rw [Category.assoc, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
    ← Category.assoc, ← Category.assoc, (isPullback_mvInter (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).w]

/-- The map `g⁻¹U ∩ g⁻¹V → U ∩ V`. -/
def mvInterMap : mvInter (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ⟶ mvInter U V :=
  (isPullback_mvInter U V).lift _ _ (mvInter_cond g U V)

@[reassoc (attr := simp)]
lemma mvInterMap_toU : mvInterMap g U V ≫ mvInterToU U V =
    mvInterToU (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ≫ g ∣_ U :=
  (isPullback_mvInter U V).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma mvInterMap_toV : mvInterMap g U V ≫ mvInterToV U V =
    mvInterToV (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ≫ g ∣_ V :=
  (isPullback_mvInter U V).lift_snd _ _ _

lemma mvInterMap_hom : mvInterMap g U V ≫ (etaleInter (opensEt U) (opensEt V)).hom =
    (etaleInter (opensEt (g ⁻¹ᵁ U)) (opensEt (g ⁻¹ᵁ V))).hom ≫ g := by
  have h₁ := MorphismProperty.Over.w (pullback.fst (toTermObj (opensEt U)) (toTermObj (opensEt V)))
  have h₂ := MorphismProperty.Over.w
    (pullback.fst (toTermObj (opensEt (g ⁻¹ᵁ U))) (toTermObj (opensEt (g ⁻¹ᵁ V))))
  change mvInterToU U V ≫ U.ι = _ at h₁
  change mvInterToU (g ⁻¹ᵁ U) (g ⁻¹ᵁ V) ≫ (g ⁻¹ᵁ U).ι = _ at h₂
  rw [← h₁, ← h₂, mvInterMap_toU_assoc, morphismRestrict_ι, Category.assoc]

/-- The map from `g⁻¹U ∩ g⁻¹V` to the base change of `U ∩ V`. -/
def bcInterHom : etaleInter (opensEt (g ⁻¹ᵁ U)) (opensEt (g ⁻¹ᵁ V)) ⟶
    (smallEtaleBaseChange g).obj (etaleInter (opensEt U) (opensEt V)) :=
  MorphismProperty.Over.homMk (pullback.lift (mvInterMap g U V) _ (mvInterMap_hom g U V))
    (pullback.lift_snd _ _ _) trivial

lemma bc_map_snd {T T' : X.Etale} (h : T' ⟶ T) :
    ((smallEtaleBaseChange g).map h).left ≫ pullback.snd T.hom g = pullback.snd T'.hom g := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

lemma bcInter_hu :
    pullback.fst (toTermObj (opensEt (g ⁻¹ᵁ U))) (toTermObj (opensEt (g ⁻¹ᵁ V))) ≫ bcOpenHom g U =
      bcInterHom g U V ≫ (smallEtaleBaseChange g).map
        (pullback.fst (toTermObj (opensEt U)) (toTermObj (opensEt V))) := by
  apply MorphismProperty.Over.Hom.ext
  change _ ≫ (bcOpenHom g U).left = (bcInterHom g U V).left ≫ _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, bc_map_fst]
    simp only [bcOpenHom, bcInterHom, MorphismProperty.Over.homMk_hom, Over.homMk_left, pullback.lift_snd_assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    exact (mvInterMap_toU g U V).symm
  · rw [Category.assoc, Category.assoc, bc_map_snd]
    simp only [bcOpenHom, bcInterHom, MorphismProperty.Over.homMk_hom, Over.homMk_left, pullback.lift_snd_assoc,
      pullback.lift_snd]
    exact MorphismProperty.Over.w
      (pullback.fst (toTermObj (opensEt (g ⁻¹ᵁ U))) (toTermObj (opensEt (g ⁻¹ᵁ V))))

lemma bcInter_hv :
    pullback.snd (toTermObj (opensEt (g ⁻¹ᵁ U))) (toTermObj (opensEt (g ⁻¹ᵁ V))) ≫ bcOpenHom g V =
      bcInterHom g U V ≫ (smallEtaleBaseChange g).map
        (pullback.snd (toTermObj (opensEt U)) (toTermObj (opensEt V))) := by
  apply MorphismProperty.Over.Hom.ext
  change _ ≫ (bcOpenHom g V).left = (bcInterHom g U V).left ≫ _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, bc_map_fst]
    simp only [bcOpenHom, bcInterHom, MorphismProperty.Over.homMk_hom, Over.homMk_left, pullback.lift_snd_assoc,
      pullback.lift_fst, pullback.lift_fst_assoc]
    exact (mvInterMap_toV g U V).symm
  · rw [Category.assoc, Category.assoc, bc_map_snd]
    simp only [bcOpenHom, bcInterHom, MorphismProperty.Over.homMk_hom, Over.homMk_left, pullback.lift_snd_assoc,
      pullback.lift_snd]
    exact MorphismProperty.Over.w
      (pullback.snd (toTermObj (opensEt (g ⁻¹ᵁ U))) (toTermObj (opensEt (g ⁻¹ᵁ V))))

lemma pbExt_Gm_section (W : X.Etale) (W' : Y.Etale) (w : W' ⟶ (smallEtaleBaseChange g).obj W)
    (t : Γ(W.left, ⊤)ˣ) :
    ((Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology Y)).map w)).comp
        (CohPb.pbExt g 0 (Gm X) W ((extFreeZeroEquiv _ _ (Gm X)).symm (Gm.mk X t)))
        (zero_add 0)).comp (Ext.mk₀ (flat g (betaGm g))) (add_zero 0) =
      (extFreeZeroEquiv _ _ (Gm Y)).symm
        (Gm.mk Y (Units.map (w.left ≫ pullback.fst W.hom g).appTop.hom.toMonoidHom t)) := by
  apply (extFreeZeroEquiv _ _ (Gm Y)).injective
  rw [Equiv.apply_symm_apply]
  set y := (extFreeZeroEquiv _ _ (Gm X)).symm (Gm.mk X t) with hy
  obtain ⟨φ, hφy⟩ : ∃ φ, Ext.mk₀ φ = y := ⟨Ext.homEquiv₀ y, Ext.homEquiv₀.symm_apply_apply y⟩
  have h0 : ∀ {Z : Scheme.{0}} {A B : SmallEtaleAbelianSheaf Z} (f : A ⟶ B),
      Ext.homEquiv₀ (Ext.mk₀ f) = f := fun f ↦ Ext.homEquiv₀.apply_symm_apply f
  have hφ : homFreeSheafEquiv _ _ _ φ = Gm.mk X t := by
    have := congrArg (extFreeZeroEquiv _ _ (Gm X)) hφy
    rw [hy, Equiv.apply_symm_apply] at this
    rw [← this]
    change _ = homFreeSheafEquiv _ _ _ (Ext.homEquiv₀ (Ext.mk₀ φ))
    rw [h0]
  rw [← hφy]
  rw [CohPb.pbExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀]
  change homFreeSheafEquiv _ _ _ (Ext.homEquiv₀ (Ext.mk₀ _)) = _
  rw [h0, Category.assoc, homFreeSheafEquiv_naturality,
    homFreeSheafEquiv_comp, homFreeSheafEquiv_inv_map]
  erw [hφ]
  have hβ : betaGm g = (adjG g).unit.app (Gm X) ≫ (smallEtalePushforward g).map (flat g (betaGm g)) := by
    have := ((adjG g).homEquiv (Gm X) (Gm Y)).apply_symm_apply (betaGm g)
    rw [Adjunction.homEquiv_unit] at this
    exact this.symm
  have hβx := congrArg (fun β : Gm X ⟶ _ ↦ β.hom.app (op W) (Gm.mk X t)) hβ
  simp only at hβx
  change (Gm Y).obj.map w.op ((flat g (betaGm g)).hom.app _
    (((adjG g).unit.app (Gm X)).hom.app (op W) (Gm.mk X t))) = _
  erw [← hβx]
  apply Gm.unit_injective
  apply Units.ext
  rw [Gm.unit_map, Gm.unit_betaGm, Gm.unit_mk, Gm.unit_mk, Units.coe_map, Scheme.Hom.comp_appTop]
  rfl

lemma etaleMVDelta_eq {Z : Scheme.{0}} (U V : Z.Etale) [Mono U.hom] [Mono V.hom]
    (h : Set.range U.hom ∪ Set.range V.hom = Set.univ) (G : SmallEtaleAbelianSheaf Z) (q : ℕ)
    (z : Ext (freeSheaf (smallEtaleSiteTopology Z) (etaleInter U V)) G q) :
    etaleMVDelta U V h G q z = (etaleMV_shortExact U V h).extClass.comp z (add_comm 1 q) :=
  rfl

variable {U V} in
lemma preimage_sup_eq_top (hUV : U ⊔ V = ⊤) : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by
  rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]

end WeilConjectures.HigherDirectImage.Curve


