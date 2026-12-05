-- Prove2me | Definitions.hex_da.hex_05.Def_WeilConjectures_CurveTrace_TraceCurveNestedBaseChange
-- name    : WeilConjectures_CurveTrace_TraceCurveNestedBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:17:48.596875+00:00
-- url     : https://prove2.me/theorems/da05af4d-fc78-5590-a210-2819e4a1b33c
-- title:
--   Nested base changes of an étale object form a cartesian square
-- statement:
--   `namedNestedPullback f g l V`: for $W\xrightarrow fX\xrightarrow gY\xrightarrow lZ$ and $V$ étale over $Z$, the iterated base change of $V$ to $W$ sits in a cartesian square over $V$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_62.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeReassociation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Nested base changes of an étale object form a cartesian square -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange
variable {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (l : Y ⟶ Z) (V : Z.Etale)

/-- The cartesian square of an iterated base change. -/
def namedNestedPullback : IsPullback
    (pullback.fst ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange l).obj V)).hom f ≫
      pullback.fst ((smallEtaleBaseChange l).obj V).hom g ≫ pullback.fst V.hom l)
    (pullback.snd ((smallEtaleBaseChange g).obj ((smallEtaleBaseChange l).obj V)).hom f)
    V.hom (f ≫ g ≫ l) :=
  (IsPullback.of_hasPullback _ f).paste_horiz
    ((IsPullback.of_hasPullback _ g).paste_horiz (IsPullback.of_hasPullback V.hom l))
end WeilConjectures.CurveTrace.Trace.IteratedBaseChange


