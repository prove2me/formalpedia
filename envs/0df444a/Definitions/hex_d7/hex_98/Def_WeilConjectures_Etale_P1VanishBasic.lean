-- Prove2me | Definitions.hex_d7.hex_98.Def_WeilConjectures_Etale_P1VanishBasic
-- name    : WeilConjectures_Etale_P1VanishBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:06.436078+00:00
-- url     : https://prove2.me/theorems/d798a3c0-08ec-5efc-9d43-ae34db905ab4
-- title:
--   Vanishing and acyclicity predicates for étale sheaves
-- statement:
--   - Vanishing of Ext is invariant under isomorphism in either variable.
--   - `Vanish T G`: $H^{q+1}(T_{ét},G)=0$ for all $q$; `Acyclic J`: $\operatorname{Ext}^{q+1}(\mathbb Z[V],J)=0$ for every étale $V$ and all $q$.
--   - The $n$-torsion of an injective sheaf is acyclic ($n\ne0$).
--   - `Vanish` is invariant under isomorphisms of sheaves and of schemes and compatible with composite pullbacks; surjectivity of restriction to $\operatorname{Spec}R/K$ transfers vanishing from $\operatorname{Spec}R$.
--   - `etaleMapTopIso W`: $W$ as the image of the final object of $W_{ét}$; Ext out of $\mathbb Z[W]$ is computed on $W$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
import Definitions.hex_39.hex_10.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbedding

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing and acyclicity predicates for étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Abstract

universe w v u₁

variable {C : Type u₁} [Category.{v} C] [Abelian C] [HasExt.{w} C]

lemma subsingleton_ext_of_iso_right {X Y Y' : C} (e : Y ≅ Y') (n : ℕ)
    (h : Subsingleton (Ext X Y n)) : Subsingleton (Ext X Y' n) :=
  (CohPb.ext_postcomp_bijective (X := X) e n).surjective.subsingleton

lemma subsingleton_ext_of_iso_left {X' X Y : C} (e : X' ≅ X) (n : ℕ)
    (h : Subsingleton (Ext X Y n)) : Subsingleton (Ext X' Y n) :=
  (CohPb.ext_precomp_bijective (Y := Y) e n).surjective.subsingleton

end Abstract

/-- All higher étale cohomology of the sheaf vanishes. -/
def Vanish (T : Scheme.{u}) (G : SmallEtaleAbelianSheaf T) : Prop :=
  ∀ q : ℕ, Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology T) (topEtale T)) G (q + 1))

/-- All higher Ext groups out of free sheaves of étale objects vanish. -/
def Acyclic {X : Scheme.{u}} (J : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ (V : X.Etale) (q : ℕ), Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) V) J (q + 1))

theorem acyclic_tors {X : Scheme.{u}} (I : SmallEtaleAbelianSheaf X) [Injective I] {n : ℕ}
    (hn : n ≠ 0) : Acyclic (LambdaInj.tors I n) :=
  fun V q ↦ LambdaInj.ext_free_tors_subsingleton (smallEtaleSiteTopology X) I hn V q

variable {T T' T'' : Scheme.{u}}

lemma vanish_of_iso {G G' : SmallEtaleAbelianSheaf T} (e : G ≅ G') (h : Vanish T G) :
    Vanish T G' :=
  fun q ↦ subsingleton_ext_of_iso_right e (q + 1) (h q)

lemma vanish_pullback_of_isIso (a : T ⟶ T') [IsIso a] {G : SmallEtaleAbelianSheaf T'}
    (h : Vanish T' G) : Vanish T ((smallEtalePullback a).obj G) := by
  intro q
  have := h q
  have h1 : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology T)
      ((smallEtaleBaseChange a).obj (topEtale T'))) ((smallEtalePullback a).obj G) (q + 1)) :=
    (CohPb.pbExt_bijective_of_isIso a (q + 1) G (topEtale T')).surjective.subsingleton
  exact subsingleton_ext_of_iso_left
    ((freeSheafFunctor (smallEtaleSiteTopology T)).mapIso (asIso (GabberAffine.tZ a))) (q + 1) h1

lemma vanish_pullback_comp (a : T ⟶ T') (b : T' ⟶ T'') {G : SmallEtaleAbelianSheaf T''}
    (h : Vanish T ((smallEtalePullback a).obj ((smallEtalePullback b).obj G))) :
    Vanish T ((smallEtalePullback (a ≫ b)).obj G) :=
  vanish_of_iso ((smallEtalePullbackComp a b).app G).symm h

lemma vanish_pullback_congr {a a' : T ⟶ T'} (e : a = a') {G : SmallEtaleAbelianSheaf T'}
    (h : Vanish T ((smallEtalePullback a).obj G)) : Vanish T ((smallEtalePullback a').obj G) := by
  subst e; exact h

lemma vanish_quotient_of_gabber {R : Type u} [CommRing R] (K : Ideal R)
    {F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of R))}
    (hG : ∀ q : ℕ, Function.Surjective (GabberAffine.res (HenselPair.specMk K) F (q + 1)))
    (h : Vanish _ F) : Vanish _ ((smallEtalePullback (HenselPair.specMk K)).obj F) := by
  intro q
  have := h q
  exact (hG q).subsingleton

/-- An étale object as the image of the final object of its own small étale site. -/
def etaleMapTopIso {X : Scheme.{u}} (W : X.Etale) [Etale W.hom] :
    (etaleMap W.hom).obj (topEtale W.left) ≅ W :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ W.hom = 𝟙 _ ≫ W.hom
    rfl)

lemma subsingleton_ext_of_restr {X : Scheme.{u}} (W : X.Etale) (G : SmallEtaleAbelianSheaf X)
    (q : ℕ) (h : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology W.left) (topEtale W.left))
      ((smallEtalePullback W.hom).obj G) q)) :
    Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) W) G q) := by
  have : Etale W.hom := W.prop
  have h1 : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology W.left) (topEtale W.left))
      ((restr W.hom).obj G) q) :=
    subsingleton_ext_of_iso_right ((restrIsoPullback W.hom).app G).symm q h
  have h2 : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X)
      ((etaleMap W.hom).obj (topEtale W.left))) G q) :=
    @Function.Surjective.subsingleton _ _ _ h1 (extRestr_bijective W.hom (topEtale W.left) G q).surjective
  exact subsingleton_ext_of_iso_left
    ((freeSheafFunctor (smallEtaleSiteTopology X)).mapIso (etaleMapTopIso W).symm) q h2

end WeilConjectures.Etale.P1Vanish


