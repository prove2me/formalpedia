-- Prove2me | Definitions.hex_4e.hex_34.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidLerayHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:56.011168+00:00
-- url     : https://prove2.me/theorems/4e34f5d4-2fca-5283-af3c-f5a7789bdfc5
-- title:
--   Higher direct images along finite morphisms
-- statement:
--   For $i$ finite: $R^qf_*(i_*G)\cong R^q(f\circ i)_*G$ (`higherDirectImagePushforwardIso`); for $g$ finite: $R^q(g\circ f)_*N\cong g_*R^qf_*N$ (`higherDirectImageCompIso`).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (Leray, with the vanishing of higher direct images along finite morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images along finite morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Push

variable {D Y X : Scheme.{u}} (i : D ⟶ Y) [IsFinite i] (f : Y ⟶ X)

/-- `R^q f_* (i_* G) ≅ R^q (i ≫ f)_* G` for `i` finite. -/
def higherDirectImagePushforwardIso (G : SmallEtaleAbelianSheaf D) :
    ∀ q, (higherDirectImage f q).obj ((smallEtalePushforward i).obj G) ≅
      (higherDirectImage (i ≫ f) q).obj G
  | 0 => (higherDirectImageZeroIso f).app _ ≪≫ (smallEtalePushforwardComp i f).app G ≪≫
      ((higherDirectImageZeroIso (i ≫ f)).app G).symm
  | n + 1 =>
    let R := injectiveResolution G
    higherDirectImageIsoHomology f (N18.pushResolution i R) n ≪≫
      (HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
        ((NatIso.mapHomologicalComplex (smallEtalePushforwardComp i f) _).app R.cocomplex) ≪≫
      (higherDirectImageIsoHomology (i ≫ f) R n).symm

end Push

section Comp

variable {Y X W : Scheme.{u}} (f : Y ⟶ X) (g : X ⟶ W) [IsFinite g]

/-- `R^q (f ≫ g)_* N ≅ g_* R^q f_* N` for `g` finite. -/
def higherDirectImageCompIso (N : SmallEtaleAbelianSheaf Y) :
    ∀ q, (higherDirectImage (f ≫ g) q).obj N ≅
      (smallEtalePushforward g).obj ((higherDirectImage f q).obj N)
  | 0 => (higherDirectImageZeroIso (f ≫ g)).app N ≪≫ ((smallEtalePushforwardComp f g).app N).symm ≪≫
      (smallEtalePushforward g).mapIso ((higherDirectImageZeroIso f).app N).symm
  | n + 1 =>
    let R := injectiveResolution N
    higherDirectImageIsoHomology (f ≫ g) R n ≪≫
      (HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
        ((NatIso.mapHomologicalComplex (smallEtalePushforwardComp f g) _).app R.cocomplex).symm ≪≫
      homologyMapExactIso (smallEtalePushforward g)
        (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) (n + 1) ≪≫
      (smallEtalePushforward g).mapIso (higherDirectImageIsoHomology f R n).symm

end Comp

end WeilConjectures.TraceFormula.Finiteness


