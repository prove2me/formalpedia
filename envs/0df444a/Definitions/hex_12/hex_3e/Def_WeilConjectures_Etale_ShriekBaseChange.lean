-- Prove2me | Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
-- name    : WeilConjectures_Etale_ShriekBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:51:19.845102+00:00
-- url     : https://prove2.me/theorems/123ecc56-efa3-40eb-8dfd-f40cc99aaa63
-- title:
--   Extension by zero: base change and composition
-- statement:
--   Let $j\colon U\to X$ be an étale morphism and $g\colon X'\to X$ any morphism of schemes; let $U'=U\times_XX'$ with projections $g'\colon U'\to U$ and $j'\colon U'\to X'$.
--
--   - On small étale sites, $j_\sharp$ followed by base change along $g$ is naturally isomorphic to base change along $g'$ followed by $j'_\sharp$.
--   - Hence $j^*g_*\cong g'_*j'^*$ (restriction after direct image), and by passing to left adjoints $g^*j_!\cong j'_!g'^*$: **extension by zero commutes with base change**.
--   - For a second étale morphism $k\colon X\to V$: $(k\circ j)_\sharp\cong k_\sharp\circ j_\sharp$, $(k\circ j)^*\cong j^*k^*$ and $(k\circ j)_!\cong k_!j_!$.
--
--   All isomorphisms are natural isomorphisms of functors on abelian étale sheaves (or on the small étale sites).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero: base change and composition -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {U X X' : Scheme.{u}} (j : U ⟶ X) [Etale j] (g : X' ⟶ X)

/-- For `W` étale over `U`, the fibre product of `W` with `X'` over `X` is the fibre product of `W` with `U'` over `U`. -/
abbrev shriekSiteIsoLeft (W : SmallEtaleSite U) :
    pullback (W.hom ≫ j) g ≅ pullback W.hom (pullback.fst j g) :=
  (pullbackRightPullbackFstIso j g W.hom).symm

omit [Etale j] in
lemma shriekSiteIso_naturality_aux {A B : Scheme.{u}} (a : A ⟶ U) (b : B ⟶ U) (φ : A ⟶ B)
    (hφ : φ ≫ b = a) :
    pullback.lift (pullback.fst (a ≫ j) g ≫ φ) (pullback.snd (a ≫ j) g)
        (by rw [Category.assoc, ← Category.assoc φ, hφ, pullback.condition]) ≫
      (pullbackRightPullbackFstIso j g b).inv =
    (pullbackRightPullbackFstIso j g a).inv ≫
      pullback.lift (pullback.fst a (pullback.fst j g) ≫ φ) (pullback.snd a (pullback.fst j g))
        (by rw [Category.assoc, hφ, pullback.condition]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [pullbackRightPullbackFstIso_inv_fst, pullback.lift_fst, pullback.lift_fst,
      pullbackRightPullbackFstIso_inv_fst_assoc]
  · apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [pullbackRightPullbackFstIso_inv_snd_fst, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
        pullbackRightPullbackFstIso_inv_snd_fst]
      simp only [Category.assoc, hφ]
    · simp only [Category.assoc]
      rw [pullbackRightPullbackFstIso_inv_snd_snd, pullback.lift_snd, pullback.lift_snd_assoc,
        pullbackRightPullbackFstIso_inv_snd_snd]

/-- On small étale sites, composition with `j` followed by base change along `g` is base change along the projection `U' ⟶ U` followed by composition with the projection `U' ⟶ X'`. -/
def shriekSiteIso :
    etaleMap j ⋙ smallEtaleBaseChange g ≅
      smallEtaleBaseChange (pullback.fst j g) ⋙ etaleMap (pullback.snd j g) :=
  NatIso.ofComponents
    (fun W ↦ MorphismProperty.Over.isoMk (shriekSiteIsoLeft j g W)
      (pullbackRightPullbackFstIso_inv_snd_snd j g W.hom))
    (by
      intro W W' φ
      apply MorphismProperty.Over.Hom.ext
      exact shriekSiteIso_naturality_aux j g W.hom W'.hom φ.left (MorphismProperty.Over.w φ))

/-- Restriction along `j` of a direct image along `g` is the direct image, along `U' ⟶ U`, of the restriction along `U' ⟶ X'`. -/
def restrPushforwardIso :
    smallEtalePushforward g ⋙ restr j ≅
      restr (pullback.snd j g) ⋙ smallEtalePushforward (pullback.fst j g) :=
  letI := Functor.isContinuous_comp (etaleMap j) (smallEtaleBaseChange g)
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology X) (smallEtaleSiteTopology X')
  letI := Functor.isContinuous_comp (smallEtaleBaseChange (pullback.fst j g))
    (etaleMap (pullback.snd j g))
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology (pullback j g))
    (smallEtaleSiteTopology X')
  Functor.sheafPushforwardContinuousComp _ _ _ _ _ _ ≪≫
    Functor.sheafPushforwardContinuousIso (shriekSiteIso j g) Ab.{u + 1}
      (smallEtaleSiteTopology U) (smallEtaleSiteTopology X') ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- Extension by zero commutes with base change: the inverse image along `g` of `j_! F` is the extension by zero along `U' ⟶ X'` of the inverse image of `F` along `U' ⟶ U`. -/
def shriekBaseChangeIso :
    shriek j ⋙ smallEtalePullback g ≅
      smallEtalePullback (pullback.fst j g) ⋙ shriek (pullback.snd j g) :=
  ((shriekAdj j).comp (smallEtalePullbackPushforwardAdjunction g)).leftAdjointUniq
    (((smallEtalePullbackPushforwardAdjunction (pullback.fst j g)).comp
      (shriekAdj (pullback.snd j g))).ofNatIsoRight (restrPushforwardIso j g).symm)

section Comp

variable {V : Scheme.{u}} (k : X ⟶ V) [Etale k]

/-- Composition with `j ≫ k` on small étale sites is composition with `j` followed by composition with `k`. -/
def etaleMapCompIso : etaleMap (j ≫ k) ≅ etaleMap j ⋙ etaleMap k :=
  NatIso.ofComponents
    (fun W ↦ MorphismProperty.Over.isoMk (Iso.refl _) (by simp))
    (by
      intro W W' φ
      apply MorphismProperty.Over.Hom.ext
      change φ.left ≫ 𝟙 W'.left = 𝟙 W.left ≫ φ.left
      rw [Category.comp_id, Category.id_comp])

/-- Restriction along a composite of étale morphisms is the composite of the restrictions. -/
def restrCompIso : restr (j ≫ k) ≅ restr k ⋙ restr j :=
  letI := Functor.isContinuous_comp (etaleMap j) (etaleMap k)
    (smallEtaleSiteTopology U) (smallEtaleSiteTopology X) (smallEtaleSiteTopology V)
  Functor.sheafPushforwardContinuousIso (etaleMapCompIso j k) Ab.{u + 1}
      (smallEtaleSiteTopology U) (smallEtaleSiteTopology V) ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- Extension by zero along a composite of étale morphisms is the composite of the extensions by zero. -/
def shriekCompIso : shriek (j ≫ k) ≅ shriek j ⋙ shriek k :=
  (shriekAdj (j ≫ k)).leftAdjointUniq
    (((shriekAdj j).comp (shriekAdj k)).ofNatIsoRight (restrCompIso j k).symm)

end Comp

end WeilConjectures.Etale


