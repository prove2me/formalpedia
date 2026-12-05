-- Prove2me | Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy
-- name    : WeilConjectures_Etale_BaseChangeEtaleHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:54.869828+00:00
-- url     : https://prove2.me/theorems/4adcc723-34e5-5e9f-962b-f3cc061d67ae
-- title:
--   Higher direct images commute with étale base change
-- statement:
--   Consider a cartesian square of schemes $Y'=Y\times_XX'$ with $g:X'\to X$ étale and $f:Y\to X$, $f':Y'\to X'$ quasi-compact and quasi-separated. For every abelian sheaf $G$ on $Y_{ét}$ and every $q\ge 0$, the base change morphism
--   $$g^{*}R^qf_{*}G\longrightarrow R^qf'_{*}\,g'^{*}G$$
--   is an isomorphism (instance `isIso_higherDirectImageBaseChange_of_etale`). The proof checks that the morphism is bijective on the stalk at every geometric point $s'$ of $X'$ (`bijective_sheafFiber_higherDirectImageBaseChange`), using the stalk comparison of the light bundle, then uses the conservativity of the family of geometric points.
--
--   This is the heavy companion of the bundle on strict henselizations along an étale morphism: it holds the stalkwise bijectivity and the instance, which that bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images commute with étale base change -/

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

end Psi

section Phi

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end Phi

section Etale

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] [Etale g]

lemma bijective_sheafFiber_higherDirectImageBaseChange {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)) := by
  have := isIso_phiY h s'
  have hχ : Function.Bijective ((sheafFiberPullbackIso g s').hom.app
      ((higherDirectImage f q).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hc : (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G) z)) =
      (stalkEquiv s' f' q ((smallEtalePullback g').obj G)).symm ∘ PhiBC h s' q G ∘
        stalkEquiv (s' ≫ g) f q G := by
    funext z
    apply (stalkEquiv s' f' q ((smallEtalePullback g').obj G)).injective
    rw [WeilConjectures.Etale.ShStalk.stalk_baseChange h s' q G z]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
  have hb : Function.Bijective (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f q).obj G) z)) := by
    rw [hc]
    exact (stalkEquiv s' f' q _).symm.bijective.comp
      ((bijective_PhiBC h s' q G).comp (stalkEquiv (s' ≫ g) f q G).bijective)
  exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s').sheafFiber.map
    (higherDirectImageBaseChange h q G) y) hχ).1 hb

/-- For étale `g`, the base change morphism `g^* R^q f_* G ⟶ R^q f'_* g'^* G` is an isomorphism. Registered as an instance. -/
instance isIso_higherDirectImageBaseChange_of_etale (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    IsIso (higherDirectImageBaseChange h q G) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : X' ↦ algPt X' t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default X' t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X' ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map (higherDirectImageBaseChange h q G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t))).sheafFiber.map
      (higherDirectImageBaseChange h q G))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact bijective_sheafFiber_higherDirectImageBaseChange h (algPt X' t) q G
  exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _

end Etale

end WeilConjectures.Etale.ShStalk


