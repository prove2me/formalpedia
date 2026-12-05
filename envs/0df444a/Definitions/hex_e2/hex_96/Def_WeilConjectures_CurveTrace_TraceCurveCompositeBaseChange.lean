-- Prove2me | Definitions.hex_e2.hex_96.Def_WeilConjectures_CurveTrace_TraceCurveCompositeBaseChange
-- name    : WeilConjectures_CurveTrace_TraceCurveCompositeBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:10:53.776415+00:00
-- url     : https://prove2.me/theorems/e2960f04-fbd3-540d-90d8-0c705c19d0dc
-- title:
--   Base change along a composite as an iterated base change
-- statement:
--   `namedSplit f g V`: the comparison map from the base change of $V$ along $g\circ f$ to its base change along $g$ then $f$, compatible with both projections.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_c9.Def_WeilConjectures_CurveTrace_TracePullbackCoh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change along a composite as an iterated base change -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.PullbackCoh
namespace WeilConjectures.CurveTrace.Trace.IteratedBaseChange

/-- Base change along a composite mapped to the iterated base change. -/
def namedSplit {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Etale) :
    (smallEtaleBaseChange (f ≫ g)).obj V ⟶
      (smallEtaleBaseChange f).obj ((smallEtaleBaseChange g).obj V) :=
  MorphismProperty.Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst V.hom (f ≫ g))
        (pullback.snd V.hom (f ≫ g) ≫ f)
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.snd V.hom (f ≫ g))
      (pullback.lift_snd _ _ _))
    (pullback.lift_snd _ _ _) trivial

theorem namedSplit_first {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Etale) :
    (namedSplit f g V).left ≫
      pullback.fst ((smallEtaleBaseChange g).obj V).hom f ≫
      pullback.fst V.hom g = pullback.fst V.hom (f ≫ g) := by
  change (pullback.lift (pullback.lift (pullback.fst V.hom (f ≫ g))
    (pullback.snd V.hom (f ≫ g) ≫ f) _) (pullback.snd V.hom (f ≫ g)) _) ≫ _ ≫ _ = _
  rw [pullback.lift_fst_assoc, pullback.lift_fst]

theorem namedSplit_base {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (V : Z.Etale) :
    (namedSplit f g V).left ≫
      pullback.snd ((smallEtaleBaseChange g).obj V).hom f =
        pullback.snd V.hom (f ≫ g) := by
  change (pullback.lift (pullback.lift (pullback.fst V.hom (f ≫ g))
    (pullback.snd V.hom (f ≫ g) ≫ f) _) (pullback.snd V.hom (f ≫ g)) _) ≫ _ = _
  exact pullback.lift_snd _ _ _

end WeilConjectures.CurveTrace.Trace.IteratedBaseChange


