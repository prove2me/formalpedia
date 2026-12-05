-- Prove2me | Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
-- name    : WeilConjectures_Etale_BaseChangeEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:05.051569+00:00
-- url     : https://prove2.me/theorems/c0d5cfbd-5de8-58be-8e3c-8713c4f33b35
-- title:
--   Strict henselizations along an étale morphism, and the stalk comparison for étale base change
-- statement:
--   Let $g:X'\to X$ be an étale morphism of schemes (universe $u$) and $s':\operatorname{Spec}\Omega\to X'$ a geometric point, $\Omega$ separably closed. Write $\mathcal O^{sh}_{s'}$ for the strict henselization at $s'$, the colimit of $\Gamma(V,\mathcal O_V)$ over the cofiltered category of étale neighbourhoods $V$ of $s'$.
--   - `compN` sends an étale neighbourhood $V\to X'$ of $s'$ to the étale neighbourhood $V\to X'\xrightarrow{g}X$ of $s'\circ g$; `mFst` and `mGraph` are the comparison maps between this functor and base change along $g$ (projection and graph morphism).
--   - `rhoInv` is the ring map $\mathcal O^{sh}_{s'}\to\mathcal O^{sh}_{g\circ s'}$ induced by `compN`; it is a two-sided inverse of the canonical map $\mathcal O^{sh}_{g\circ s'}\to\mathcal O^{sh}_{s'}$, so this map and the induced morphism of spectra are isomorphisms (instances `isIso_rho`, `isIso_psi`).
--   - For a cartesian square $Y'=Y\times_XX'$ with $f:Y\to X$ and $f':Y'\to X'$ quasi-compact and quasi-separated, the morphism $Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'}\to Y\times_X\operatorname{Spec}\mathcal O^{sh}_{g\circ s'}$ is a pullback of the isomorphism above, hence an isomorphism, and the induced map on étale cohomology of these strictly henselian base changes (`bijective_PhiBC`) is bijective in every degree $q$, for every abelian sheaf on $Y$.
--
--   **Formalization Note.** The cohomology groups are $\operatorname{Ext}^q$ out of the free sheaf on the final object; the last statements assume only that $\psi$ is an isomorphism, which the instance supplies when $g$ is étale.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_66.hex_ae.Def_WeilConjectures_Etale_StalkBaseChangeThm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Strict henselizations along an étale morphism, and the stalk comparison for étale base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim CohPb

section Psi

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [Etale g] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

/-- Composition with `g`: an étale neighbourhood of `s'` over `X'` viewed as an étale neighbourhood of `s' ≫ g` over `X`. -/
def compN : Nbhd s' ⥤ Nbhd (s' ≫ g) where
  obj W := ⟨(MorphismProperty.Over.mk ⊤ (W.1.hom ≫ g)
      (by have : Etale W.1.hom := W.1.prop; exact (inferInstance : Etale (W.1.hom ≫ g))) :
        X.Etale),
    Over.homMk W.2.left (by
      have hw : W.2.left ≫ W.1.hom = s' := Over.w W.2
      change W.2.left ≫ W.1.hom ≫ g = s' ≫ g
      rw [← Category.assoc, hw])⟩
  map {W W'} a := ⟨MorphismProperty.Over.homMk a.1.left (by
      change a.1.left ≫ W'.1.hom ≫ g = W.1.hom ≫ g
      rw [← Category.assoc, MorphismProperty.Over.w a.1]) trivial, by
    apply Over.OverMorphism.ext
    change W.2.left ≫ a.1.left = W'.2.left
    exact congrArg CommaMorphism.left a.2⟩
  map_id W := rfl
  map_comp a b := rfl

/-- The first projection from the base change along `g` of the composite neighbourhood back to the neighbourhood `V`. -/
def mFst (V : Nbhd (s' ≫ g)) : (compN g s').obj ((bcN g s').obj V) ⟶ V :=
  ⟨MorphismProperty.Over.homMk (bcFst g s' V) pullback.condition trivial, by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _⟩

/-- The graph morphism from an étale neighbourhood `W` of `s'` to the base change along `g` of its composite with `g`. -/
def mGraph (W : Nbhd s') : W ⟶ (bcN g s').obj ((compN g s').obj W) :=
  ⟨MorphismProperty.Over.homMk (pullback.lift (𝟙 _) W.1.hom (Category.id_comp _))
      (pullback.lift_snd _ _ _) trivial, by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (W.2.left ≫ pullback.lift (𝟙 _) W.1.hom (Category.id_comp _)) ≫ pullback.fst _ _ =
        pullback.lift W.2.left s' _ ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
    · change (W.2.left ≫ pullback.lift (𝟙 _) W.1.hom (Category.id_comp _)) ≫ pullback.snd _ _ =
        pullback.lift W.2.left s' _ ≫ pullback.snd _ _
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact Over.w W.2⟩

/-- The ring map from the strict henselization at `s'` to the strict henselization at `s' ≫ g`, inverse to `rho`. -/
def rhoInv : OSh s' ⟶ OSh (s' ≫ g) :=
  colimit.desc (shDiagram s')
    { pt := OSh (s' ≫ g)
      ι :=
        { app W := colimit.ι (shDiagram (s' ≫ g)) (op ((compN g s').obj W.unop))
          naturality {_ _} a :=
            (colimit.w (shDiagram (s' ≫ g)) ((compN g s').map a.unop).op).trans
              (Category.comp_id _).symm } }

lemma rho_rhoInv : rho g s' ≫ rhoInv g s' = 𝟙 _ := by
  apply colimit.hom_ext
  intro V
  rw [← Category.assoc, ι_rho, Category.assoc, rhoInv, colimit.ι_desc, Category.comp_id]
  exact colimit.w (shDiagram (s' ≫ g)) (mFst g s' V.unop).op

lemma rhoInv_rho : rhoInv g s' ≫ rho g s' = 𝟙 _ := by
  apply colimit.hom_ext
  intro W
  rw [← Category.assoc, rhoInv, colimit.ι_desc, Category.comp_id]
  change colimit.ι (shDiagram (s' ≫ g)) (op ((compN g s').obj W.unop)) ≫ rho g s' = _
  rw [ι_rho, ← colimit.w (shDiagram s') (mGraph g s' W.unop).op, ← Category.assoc]
  change ((mGraph g s' W.unop).1.left ≫ bcFst g s' ((compN g s').obj W.unop)).appTop ≫ _ = _
  rw [show (mGraph g s' W.unop).1.left ≫ bcFst g s' ((compN g s').obj W.unop) = 𝟙 _ from
    pullback.lift_fst _ _ _, Scheme.Hom.id_appTop]
  exact Category.id_comp _

/-- For étale `g`, the comparison map of strict henselizations is an isomorphism. Registered as an instance. -/
instance isIso_rho : IsIso (rho g s') := ⟨rhoInv g s', rho_rhoInv g s', rhoInv_rho g s'⟩

/-- For étale `g`, the morphism of spectra of strict henselizations is an isomorphism. Registered as an instance. -/
instance isIso_psi : IsIso (psi g s') := by
  rw [psi]
  infer_instance

end Psi

section Phi

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

lemma isPullback_phiY : IsPullback (phiY h s') (pullback.snd f' (tc s'))
    (pullback.snd f (tc (s' ≫ g))) (psi g s') := by
  have outer := (IsPullback.of_hasPullback f' (tc s')).paste_horiz h
  rw [← phiY_psh h s', ← psi_tc g s'] at outer
  exact IsPullback.of_right outer (phiY_snd h s') (IsPullback.of_hasPullback f (tc (s' ≫ g)))

lemma isIso_phiY [IsIso (psi g s')] : IsIso (phiY h s') :=
  (isPullback_phiY h s').isIso_fst_of_isIso

lemma isIso_tY [IsIso (phiY h s')] : IsIso (tY h s') := by
  have hs : (tY h s').left ≫ pullback.snd (𝟙 _) (phiY h s') = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsIso ((tY h s').left ≫ pullback.snd (𝟙 _) (phiY h s')) := by rw [hs]; infer_instance
  have : IsIso (tY h s').left := IsIso.of_isIso_comp_right _ (pullback.snd (𝟙 _) (phiY h s'))
  let e := MorphismProperty.Over.isoMk (asIso (tY h s').left) (MorphismProperty.Over.w (tY h s'))
  have he : e.hom = tY h s' := MorphismProperty.Over.Hom.ext rfl
  rw [← he]
  infer_instance

lemma isIso_thetaBC (G : SmallEtaleAbelianSheaf Y) : IsIso (thetaBC h s' G) := by
  rw [thetaBC]
  infer_instance

theorem bijective_PhiBC [IsIso (phiY h s')] (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (PhiBC h s' q G) := by
  have := isIso_tY h s'
  have := isIso_thetaBC h s' G
  have h1 := CohPb.ext_conj_bijective (asIso ((freeSheafFunctor _).map (tY h s')))
    (asIso (thetaBC h s' G)) q
  have h2 := CohPb.pbExt_bijective_of_isIso (phiY h s') q ((smallEtalePullback (psh (s' ≫ g) f)).obj G)
    (topEt _)
  have h3 := CohPb.ext_postcomp_bijective (Y := (pstar (psh (s' ≫ g) f)).obj G)
    (X := freeSheaf (Scheme.smallEtaleTopology (Ysh (s' ≫ g) f)) (topEt _))
    ((pstarIso (psh (s' ≫ g) f)).app G) q
  exact h1.comp (h2.comp h3)

end Phi

section Etale

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] [Etale g]

end Etale

end WeilConjectures.Etale.ShStalk


