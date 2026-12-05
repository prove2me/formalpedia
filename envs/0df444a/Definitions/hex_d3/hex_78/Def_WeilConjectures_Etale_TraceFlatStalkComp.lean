-- Prove2me | Definitions.hex_d3.hex_78.Def_WeilConjectures_Etale_TraceFlatStalkComp
-- name    : WeilConjectures_Etale_TraceFlatStalkComp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:18:00.566184+00:00
-- url     : https://prove2.me/theorems/d3783e72-e0d9-53bf-95d7-b5ade9e396e3
-- title:
--   Lifting neighbourhoods through a composite
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$, a geometric point $s$ of $Z$ and a fibre point $t$ of $g\circ f$, lifts of neighbourhoods along $g\circ f$ and along $g$ then $f$ agree (private lemma).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_20.hex_5d.Def_WeilConjectures_Etale_TraceFlatCompositionPullbackLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting neighbourhoods through a composite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.CurveTrace.Trace.IteratedBaseChange

namespace WeilConjectures.Etale.TraceFlat

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Z)
  (t : FibPt (f ≫ g) s)

set_option quotPrecheck false in
local notation "u" => (⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩ : FibPt g s)
set_option quotPrecheck false in
local notation "w" => (⟨t.val, rfl⟩ : FibPt f (t.val ≫ f))
local notation "bc" => smallEtaleBaseChange

set_option backward.isDefEq.respectTransparency.types false in
private theorem liftPt_comp {V : Z.Etale} (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    let k : (bc (f ≫ g)).obj V ⟶ (bc f).obj ((bc g).obj V) :=
      namedSplit f g V
    (Scheme.pointSmallEtale t.val).fiber.map k (liftPt (f ≫ g) s t x) =
      liftPt f (t.val ≫ f) w (liftPt g s u x) := by
  intro k
  apply Over.OverMorphism.ext
  exact namedSplit_lift f g V x.left t.val ((Over.w x).trans t.property.symm)

end WeilConjectures.Etale.TraceFlat


