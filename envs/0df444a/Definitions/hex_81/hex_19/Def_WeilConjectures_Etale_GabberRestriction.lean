-- Prove2me | Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
-- name    : WeilConjectures_Etale_GabberRestriction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:48.31319+00:00
-- url     : https://prove2.me/theorems/81196fa0-b65f-57fe-ae2c-2730a47dc956
-- title:
--   Restriction maps to a closed subscheme and the killing properties behind Gabber's affine theorem
-- statement:
--   Let $i:Z\to X$ be a morphism of schemes (universe $u$).
--   - `tZ i`: the isomorphism from the final étale object of $Z$ to the base change along $i$ of the final étale object of $X$ (instance `isIso_tZ`); `tau i` the induced map $\mathbb Z_Z\to i^{*}\mathbb Z_X$ of free sheaves on the final objects.
--   - `res i F q`: the restriction map $H^q(X_{ét},F)\to H^q(Z_{ét},i^{*}F)$ (as $\operatorname{Ext}^q$ out of the free sheaf on the final object); in degree $0$ it is the unit $F\to i_*i^{*}F$ on global sections (`homFreeSheafEquiv_res_zero`).
--   - The killing property for $X$: every class $\xi\in H^{q+1}(X_{ét},F)$ of a torsion sheaf $F$ is killed by some injection $F\to F'$ into a torsion sheaf.
--   - The restricted killing property: the same for classes in $H^{q+1}(Z_{ét},i^{*}F)$, killed by $i^{*}$ of an injection $F\to F'$ of torsion sheaves on $X$.
--
--   The two properties are hypotheses, not asserted here.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_64.hex_ea.Def_WeilConjectures_Etale_FreeIsoCoherence
import Definitions.hex_c4.hex_ad.Def_WeilConjectures_Etale_GabberInduction
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps to a closed subscheme and the killing properties behind Gabber's affine theorem -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- The isomorphism from the final étale object of `Z` to the base change of the final étale object of `X`. -/
def tZ : topEtale Z ⟶ (smallEtaleBaseChange i).obj (topEtale X) :=
  MorphismProperty.Over.homMk (pullback.lift i (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _) trivial

/-- `tZ i` is an isomorphism. Registered as an instance. -/
instance isIso_tZ : IsIso (tZ i) := by
  have hs : (tZ i).left ≫ pullback.snd (𝟙 _) i = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsIso ((tZ i).left ≫ pullback.snd (𝟙 _) i) := by rw [hs]; infer_instance
  have : IsIso (tZ i).left := IsIso.of_isIso_comp_right _ (pullback.snd (𝟙 _) i)
  let e := MorphismProperty.Over.isoMk (asIso (tZ i).left) (MorphismProperty.Over.w (tZ i))
  have he : e.hom = tZ i := MorphismProperty.Over.Hom.ext rfl
  rw [← he]
  infer_instance

/-- The map from the free sheaf on the final object of `Z` to the pullback of the free sheaf on the final object of `X`. -/
def tau : freeSheaf (smallEtaleSiteTopology Z) (topEtale Z) ⟶
    (smallEtalePullback i).obj (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) :=
  (freeSheafFunctor _).map (tZ i) ≫ (pullbackFreeIso i (topEtale X)).inv

/-- The restriction map `H^q(X, F) → H^q(Z, i^* F)`. -/
abbrev res (F : SmallEtaleAbelianSheaf X) (q : ℕ) :=
  Gabber.res (smallEtalePullback i) (tau i) F q

lemma homFreeSheafEquiv_inv_map (W : X.Etale) {F : SmallEtaleAbelianSheaf X}
    (φ : freeSheaf (smallEtaleSiteTopology X) W ⟶ F) :
    homFreeSheafEquiv _ _ _ ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ) =
      ((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op W)
        (homFreeSheafEquiv _ _ _ φ) := by
  have h1 := homEquiv_leftAdjFreeIso_hom (smallEtaleSiteTopology Z) (smallEtaleSiteTopology X)
    (smallEtaleBaseChange i) (smallEtalePullbackPushforwardAdjunction i) W
    ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ)
  rw [Iso.hom_inv_id_assoc, Adjunction.homEquiv_unit] at h1
  have hn := (smallEtalePullbackPushforwardAdjunction i).unit_naturality φ
  have h1' := hn.symm.trans h1
  have h2 := homFreeSheafEquiv_homFreePush (smallEtaleSiteTopology Z) (smallEtaleSiteTopology X)
    (smallEtaleBaseChange i) W ((pullbackFreeIso i W).inv ≫ (smallEtalePullback i).map φ)
  exact h2.symm.trans ((congrArg (homFreeSheafEquiv _ W _) h1'.symm).trans
    (homFreeSheafEquiv_comp _ φ _))

lemma homFreeSheafEquiv_res_zero (F : SmallEtaleAbelianSheaf X)
    (φ : freeSheaf (smallEtaleSiteTopology X) (topEtale X) ⟶ F) :
    homFreeSheafEquiv _ _ _ (Ext.homEquiv₀ (res i F 0 (Ext.mk₀ φ))) =
      ((smallEtalePullback i).obj F).obj.map (tZ i).op
        (((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op (topEtale X))
          (homFreeSheafEquiv _ _ _ φ)) := by
  rw [Gabber.res_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  change homFreeSheafEquiv _ _ _ (Ext.homEquiv₀ (Ext.mk₀ _)) = _
  rw [show Ext.homEquiv₀ (Ext.mk₀ (tau i ≫ (smallEtalePullback i).map φ)) =
    tau i ≫ (smallEtalePullback i).map φ from Ext.homEquiv₀.apply_symm_apply _, tau,
    Category.assoc, homFreeSheafEquiv_naturality, homFreeSheafEquiv_inv_map]

/-- Every positive-degree class of a torsion sheaf on `X` is killed by an injection into a torsion sheaf. -/
def KillsTorsionClasses (X : Scheme.{u}) : Prop :=
  ∀ (q : ℕ) (F : SmallEtaleAbelianSheaf X), HenselPair.IsTorsionSheaf F →
    ∀ ξ : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F (q + 1),
      ∃ (F' : SmallEtaleAbelianSheaf X) (m : F ⟶ F'), Mono m ∧ HenselPair.IsTorsionSheaf F' ∧
        ξ.comp (Ext.mk₀ m) (add_zero _) = 0

/-- Every positive-degree class of `i^* F` on `Z` is killed by pulling back an injection of torsion sheaves on `X`. -/
def KillsRestrictedTorsionClasses : Prop :=
  ∀ (q : ℕ) (F : SmallEtaleAbelianSheaf X), HenselPair.IsTorsionSheaf F →
    ∀ ξ : Ext (freeSheaf (smallEtaleSiteTopology Z) (topEtale Z)) ((smallEtalePullback i).obj F)
      (q + 1), ∃ (F' : SmallEtaleAbelianSheaf X) (m : F ⟶ F'), Mono m ∧
        HenselPair.IsTorsionSheaf F' ∧ ξ.comp (Ext.mk₀ ((smallEtalePullback i).map m)) (add_zero _) = 0

end WeilConjectures.Etale.GabberAffine


