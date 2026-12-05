-- Prove2me | Definitions.hex_00.hex_04.Def_WeilConjectures_Etale_TraceFlatCompositionGeometricFibre
-- name    : WeilConjectures_Etale_TraceFlatCompositionGeometricFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:03.203398+00:00
-- url     : https://prove2.me/theorems/0004dde5-e52d-57cc-9bfa-436f199beab8
-- title:
--   Geometric fibres of a composite
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$ and $s:\operatorname{Spec}K\to Z$: `geometricCompMap f g s` is the map of geometric fibres $X\times_Z\operatorname{Spec}K\to Y\times_Z\operatorname{Spec}K$, which makes the square with $f$ cartesian; `geometricCompPoint t w` sends a fibre point $w$ of $f$ over a fibre point $t$ of $g$ to a fibre point of this map.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric fibres of a composite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Z)

/-- The map of geometric fibres induced by `f` for a composite `f ≫ g`. -/
def geometricCompMap : pullback s (f ≫ g) ⟶ pullback s g :=
  pullback.lift (pullback.fst s (f ≫ g)) (pullback.snd s (f ≫ g) ≫ f)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

theorem geometricCompMap_fst :
    geometricCompMap f g s ≫ pullback.fst s g = pullback.fst s (f ≫ g) :=
  pullback.lift_fst _ _ _

theorem geometricCompMap_snd :
    geometricCompMap f g s ≫ pullback.snd s g = pullback.snd s (f ≫ g) ≫ f :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency.types false in

theorem geometricCompMap_isPullback :
    IsPullback (pullback.snd s (f ≫ g)) (geometricCompMap f g s) f (pullback.snd s g) := by
  have outer : IsPullback (geometricCompMap f g s ≫ pullback.fst s g)
      (pullback.snd s (f ≫ g)) s (f ≫ g) :=
    (geometricCompMap_fst f g s).symm ▸ IsPullback.of_hasPullback s (f ≫ g)
  exact (outer.of_right (geometricCompMap_snd f g s) (IsPullback.of_hasPullback s g)).flip

set_option backward.isDefEq.respectTransparency.types false in

/-- A fibre point of the composite seen over a fibre point of `g`. -/
def geometricCompPoint (t : FibPt g s) (w : FibPt f t.val) :
    FibPt (geometricCompMap f g s) (geometricLift g s t) := by
  let a := fibPtCompEquiv f g s ⟨t, w⟩
  refine ⟨geometricLift (f ≫ g) s a, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, geometricCompMap_fst]
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, geometricCompMap_snd, ← Category.assoc, geometricLift_snd, geometricLift_snd]
    exact w.property

end WeilConjectures.Etale.TraceFlat


