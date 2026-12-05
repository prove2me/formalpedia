-- Prove2me | Definitions.hex_d7.hex_d4.Def_WeilConjectures_CurveTrace_PerfectRegularFibres
-- name    : WeilConjectures_CurveTrace_PerfectRegularFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:02:43.450476+00:00
-- url     : https://prove2.me/theorems/d7d46a76-63e7-5cad-99d6-f82e5ab3deb5
-- title:
--   Deck transformations act on fibre points
-- statement:
--   `postDeck P s g t` $=t$ followed by the automorphism $g$ of the étale cover $P$; lifts to base-changed neighbourhoods are compatible with it.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_2a.hex_cd.Def_WeilConjectures_CurveTrace_PerfectLocallyConstantFibres

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Deck transformations act on fibre points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.GaloisPush

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (P : X.Etale) [IsFinite P.hom]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (A : Ab.{1})

/-- A fibre point moved by an automorphism of the cover. -/
def postDeck (g : Aut P) (t : FibPt P.hom s) : FibPt P.hom s :=
  ⟨t.val ≫ g.hom.left, by
    rw [Category.assoc, MorphismProperty.Over.w]
    exact t.property⟩

omit [IsFinite P.hom] in
theorem fibLift_deck (g : Aut P) (t : FibPt P.hom s) (V : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    fibLift P.hom s x.left (Over.w x) t ≫ deckBaseChange P g V =
      fibLift P.hom s x.left (Over.w x) (postDeck P s g t) := by
  apply pullback.hom_ext <;> simp [fibLift, deckBaseChange, postDeck, Category.assoc]

end WeilConjectures.CurveTrace.GaloisPush


