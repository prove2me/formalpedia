-- Prove2me | Definitions.hex_2a.hex_d3.Def_WeilConjectures_Etale_ProperBaseChangeInj
-- name    : WeilConjectures_Etale_ProperBaseChangeInj
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:45.584761+00:00
-- url     : https://prove2.me/theorems/2ad38d8b-c54c-5c7e-a33f-606f8dd94b7b
-- title:
--   Higher direct images of a composite when the first has no higher direct images
-- statement:
--   For $f:Y\to X$, $g:X\to Z$ (universe $0$) and an abelian sheaf $A$ on $Y_{ét}$ with $R^{n+1}f_*A=0$ for all $n$, `higherDirectImageCompIso` gives $R^{n+1}(g\circ f)_*A\cong R^{n+1}g_*(f_*A)$, by pushing an injective resolution of $A$ forward along $f$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Higher direct images of a composite when the first has no higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale WeilConjectures.Etale.HenselPair

set_option backward.isDefEq.respectTransparency.types false

/-- Higher direct images of a composite when the first map has no higher direct images. -/
def higherDirectImageCompIso {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : X ⟶ Z)
    (A : SmallEtaleAbelianSheaf Y) (hf : ∀ n : ℕ, IsZero ((higherDirectImage f (n + 1)).obj A))
    (n : ℕ) :
    (higherDirectImage (f ≫ g) (n + 1)).obj A ≅
      (higherDirectImage g (n + 1)).obj ((smallEtalePushforward f).obj A) :=
  let R := injectiveResolution A
  let J := TraceFormula.Additivity.pushResolutionOfVanish f R hf
  higherDirectImageIsoHomology (f ≫ g) R n ≪≫
    (HomologicalComplex.homologyFunctor _ _ (n + 1)).mapIso
      ((NatIso.mapHomologicalComplex (smallEtalePushforwardComp f g) _).app R.cocomplex).symm ≪≫
    (higherDirectImageIsoHomology g J n).symm

end WeilConjectures.Etale.ProperBaseChange


