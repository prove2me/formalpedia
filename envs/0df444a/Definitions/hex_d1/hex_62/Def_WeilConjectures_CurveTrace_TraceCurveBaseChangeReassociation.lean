-- Prove2me | Definitions.hex_d1.hex_62.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeReassociation
-- name    : WeilConjectures_CurveTrace_TraceCurveBaseChangeReassociation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:16:41.197298+00:00
-- url     : https://prove2.me/theorems/d162c6de-7255-5c18-94ac-140e35e25e95
-- title:
--   Reassociating a base change
-- statement:
--   `namedAssocTransport f g l V`: the identification of the base changes of $V$ along $f\circ(g\circ l)$ and $(f\circ g)\circ l$ written as composites of morphisms.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_96.Def_WeilConjectures_CurveTrace_TraceCurveCompositeBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Reassociating a base change -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange

/-- Base changes along the two bracketings of a triple composite. -/
def namedAssocTransport {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y)
    (l : Y ⟶ Z) (V : Z.Etale) :
    (smallEtaleBaseChange (f ≫ g ≫ l)).obj V ⟶
      (smallEtaleBaseChange ((f ≫ g) ≫ l)).obj V :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst V.hom (f ≫ g ≫ l))
      (pullback.snd V.hom (f ≫ g ≫ l))
      (by rw [pullback.condition, Category.assoc f g l]))
    (pullback.lift_snd _ _ _) trivial

end WeilConjectures.CurveTrace.Trace.IteratedBaseChange


