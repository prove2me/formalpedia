-- Prove2me | Definitions.hex_20.hex_5d.Def_WeilConjectures_Etale_TraceFlatCompositionPullbackLift
-- name    : WeilConjectures_Etale_TraceFlatCompositionPullbackLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:16:37.589243+00:00
-- url     : https://prove2.me/theorems/205d304a-b447-5455-a132-234a252968ee
-- title:
--   Lifts into iterated fibre products
-- statement:
--   Lifts into $V\times_Z X$ (along $g\circ f$) composed with the comparison to the iterated fibre product $(V\times_ZY)\times_YX$ are the iterated lifts (`namedSplit_lift`, and a private version in any category with pullbacks).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_96.Def_WeilConjectures_CurveTrace_TraceCurveCompositeBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifts into iterated fibre products -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.Trace.IteratedBaseChange

namespace WeilConjectures.Etale.TraceFlat

private theorem lift_nested_of_projections {C : Type*} [Category* C] [HasPullbacks C]
    {X Y Z V T : C} (f : X ⟶ Y) (g : Y ⟶ Z) (v : V ⟶ Z)
    (k : pullback v (f ≫ g) ⟶ pullback (pullback.snd v g) f)
    (hk₁ : k ≫ pullback.fst (pullback.snd v g) f ≫ pullback.fst v g = pullback.fst v (f ≫ g))
    (hk₂ : k ≫ pullback.snd (pullback.snd v g) f = pullback.snd v (f ≫ g))
    (x : T ⟶ V) (t : T ⟶ X) (h : x ≫ v = t ≫ (f ≫ g)) :
    (pullback.lift x t h : T ⟶ pullback v (f ≫ g)) ≫ k =
      pullback.lift (pullback.lift x (t ≫ f) (h.trans (Category.assoc t f g).symm))
        t (pullback.lift_snd _ _ _) := by
  let H := (IsPullback.of_hasPullback (pullback.snd v g) f).paste_horiz
    (IsPullback.of_hasPullback v g)
  apply H.hom_ext
  · simp only [Category.assoc, hk₁, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, hk₂, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency.types false in

theorem namedSplit_lift {X Y Z T : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (V : Z.Etale) (x : T ⟶ V.left) (t : T ⟶ X) (h : x ≫ V.hom = t ≫ (f ≫ g)) :
    (pullback.lift x t h : T ⟶ pullback V.hom (f ≫ g)) ≫ (namedSplit f g V).left =
      (pullback.lift (pullback.lift x (t ≫ f) (h.trans (Category.assoc t f g).symm))
        t (pullback.lift_snd _ _ _) : T ⟶ pullback (pullback.snd V.hom g) f) :=
  lift_nested_of_projections f g V.hom (namedSplit f g V).left
    (namedSplit_first f g V) (namedSplit_base f g V) x t h

end WeilConjectures.Etale.TraceFlat


