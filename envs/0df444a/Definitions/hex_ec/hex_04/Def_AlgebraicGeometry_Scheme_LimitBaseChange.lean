-- Prove2me | Definitions.hex_ec.hex_04.Def_AlgebraicGeometry_Scheme_LimitBaseChange
-- name    : AlgebraicGeometry_Scheme_LimitBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:08.726583+00:00
-- url     : https://prove2.me/theorems/ec0454af-94b6-5dd7-8b28-d4382dbd27b7
-- title:
--   Base change of a cone of schemes along a morphism to one of its terms
-- statement:
--   Let $D:I\to\mathrm{Sch}$ be a diagram of schemes with a cone $c$ (vertex $S$), $i\in I$ and $f:Y\to D(i)$. `baseChangeLimitCone D c i f` is the cone with vertex $S\times_{D(i)}Y$ over the diagram $j\mapsto D(j)\times_{D(i)}Y$, indexed by the objects $j\to i$ over $i$: one views $D$ and $c$ over $D(i)$, pulls back along $f$, and forgets the structure over $Y$. The file only constructs the cone; that it is a limit cone when $c$ is a limit with affine transition maps is the cited lemma.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.3 (tag 01YZ), p. 2. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of a cone of schemes along a morphism to one of its terms -/

set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

/-- The cone obtained from a cone over `D` by restricting to objects over `i` and pulling back along `f : Y ⟶ D.obj i`. -/
def baseChangeLimitCone {I : Type v} [Category.{w} I]
    (D : I ⥤ AlgebraicGeometry.Scheme.{u}) (c : Cone D)
    (i : I) {Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ D.obj i) :
    Cone (((Over.post (X := i) D) ⋙ Over.pullback f) ⋙ Over.forget Y) :=
  (Over.forget Y).mapCone ((Over.pullback f).mapCone ((Over.conePost D i).obj c))

end AlgebraicGeometry.Scheme


