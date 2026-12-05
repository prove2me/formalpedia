-- Prove2me | Definitions.hex_09.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKRelativeModel
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:14:07.788471+00:00
-- url     : https://prove2.me/theorems/09cd4d2e-c77a-5616-8b2d-dedb41bb3361
-- title:
--   Base change of compactification models
-- statement:
--   Here a `Model f` of $f:X\to S$ is a factorization $X\xrightarrow{j}P\xrightarrow{p}S$ with $j$ an open immersion and $p$ proper, and `higher c m` $=R^mp_*\circ j_!$. `relativeModel`: the base change of a model along a pullback square, locally projective when the original is.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_d0.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of compactification models -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (locallyProjective_pullback_fst)

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The base change of a compactification model along a pullback square. -/
def relativeModel {X S X' S' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
    (g : X' ⟶ X) (s : S' ⟶ S) (h : IsPullback g f' f s) (c : Model f) :
    Model f' := by
  let h' : IsPullback g f' (c.j ≫ c.p) s := c.fac.symm ▸ h
  let b := (IsPullback.of_hasPullback s c.p).flip
  let j' : X' ⟶ pullback s c.p :=
    pullback.lift f' (g ≫ c.j) (by rw [Category.assoc, c.fac, h.w])
  have hjfst : j' ≫ pullback.fst s c.p = f' := pullback.lift_fst _ _ _
  have htotal : IsPullback g (j' ≫ pullback.fst s c.p) (c.j ≫ c.p) s := by
    rw [hjfst]
    exact h'
  have hj : IsPullback g j' c.j (pullback.snd s c.p) :=
    htotal.of_bot (pullback.lift_snd _ _ _).symm b
  haveI : IsOpenImmersion j' :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj inferInstance
  exact ⟨pullback s c.p, j', pullback.fst s c.p, pullback.lift_fst _ _ _⟩

theorem relativeModel_locallyProjective {K : Type} [Field K]
    {X S X' S' : Scheme.{0}} {f : X ⟶ S} {f' : X' ⟶ S'}
    (g : X' ⟶ X) (s : S' ⟶ S) (h : IsPullback g f' f s) (c : Model f)
    (w : S ⟶ Spec (.of K)) [LocallyOfFiniteType (s ≫ w)]
    (hc : LocallyProjective K c.p) :
    LocallyProjective K (relativeModel g s h c).p :=
  locallyProjective_pullback_fst s c.p w hc

end WeilConjectures.PoincareDuality.TraceFK


