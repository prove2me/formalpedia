-- Prove2me | Definitions.hex_66.hex_ae.Def_WeilConjectures_Etale_StalkBaseChangeThm
-- name    : WeilConjectures_Etale_StalkBaseChangeThm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:22:27.748388+00:00
-- url     : https://prove2.me/theorems/66ae657c-7a36-55f3-825c-dda950a49ff4
-- title:
--   The base change map of higher direct images on sections
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field. The map $R^qf_*G\to g_*R^qf'_*g'^{*}G$ sends the image of a class $x$ over $V$ to the image of its base change (`toPush_toHigherDirectImage`), and the base change morphism $g^{*}R^qf_*G\to R^qf'_*g'^{*}G$ composed with the unit of $g^{*}\dashv g_*$ is that map (`baseChange_unit`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_86.hex_ad.Def_WeilConjectures_Etale_StalkBaseChangeSec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change map of higher direct images on sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim CohPb

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

lemma toPush_toHigherDirectImage (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : X.Etale)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    (higherDirectImageToPush h q G).hom.app (op V) ((toHigherDirectImage f q G).app (op V) x) =
      (toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app
        (op ((smallEtaleBaseChange g).obj V)) (relHBaseChange h q G V x) := by
  have e := ((sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{u + 1}).homEquiv
    (relHPre f q G) ((smallEtalePushforward g).obj
      ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)))).apply_symm_apply
    (relHBaseChangePre h q G ≫ Functor.whiskerLeft (smallEtaleBaseChange g).op
      (toSheafify (smallEtaleSiteTopology X') (relHPre f' q ((smallEtalePullback g').obj G))))
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op V)) x

lemma baseChange_unit (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : X.Etale)
    (y : ((higherDirectImage f q).obj G).obj.obj (op V)) :
    (higherDirectImageBaseChange h q G).hom.app (op ((smallEtaleBaseChange g).obj V))
        (((smallEtalePullbackPushforwardAdjunction g).unit.app
          ((higherDirectImage f q).obj G)).hom.app (op V) y) =
      (higherDirectImageToPush h q G).hom.app (op V) y := by
  have e := ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply
    (higherDirectImageToPush h q G)
  rw [Adjunction.homEquiv_unit] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t ↦ t.hom) e) (op V)) y

end WeilConjectures.Etale.ShStalk


