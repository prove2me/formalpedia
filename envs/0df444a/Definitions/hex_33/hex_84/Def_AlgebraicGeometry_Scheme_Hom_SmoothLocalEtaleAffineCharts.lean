-- Prove2me | Definitions.hex_33.hex_84.Def_AlgebraicGeometry_Scheme_Hom_SmoothLocalEtaleAffineCharts
-- name    : AlgebraicGeometry_Scheme_Hom_SmoothLocalEtaleAffineCharts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:07.463848+00:00
-- url     : https://prove2.me/theorems/3384f9ff-d5db-53e6-a14b-ebbe4ca46ed4
-- title:
--   The dimension condition $(\ast)_d$ for the trace morphism
-- statement:
--   A morphism $f:X\to Y$ satisfies `traceStarCondition f d` if there is an open $U\subseteq X$ such that $f|_U$ is flat, locally of finite presentation, quasi-compact and quasi-separated, the fibres of $f|_U$ have dimension $\le d$, and every non-empty fibre of $f$ on $X\setminus U$ has dimension $<d$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Theorem 2.9, condition $(\ast)_d$, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The dimension condition $(\ast)_d$ for the trace morphism -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

/-- There is an open `U` on which `f` is flat, of finite presentation, quasi-compact and quasi-separated with fibres of dimension `≤ d`, the fibres of the complement having dimension `< d`. -/
def AlgebraicGeometry.Scheme.Hom.traceStarCondition
    {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∃ U : X.Opens,
    Flat (U.ι ≫ f) ∧ LocallyOfFinitePresentation (U.ι ≫ f) ∧
    QuasiCompact (U.ι ≫ f) ∧ QuasiSeparated (U.ι ≫ f) ∧
    (∀ y : Y, topologicalKrullDim {x : X // f x = y ∧ x ∈ U} ≤ d) ∧
    (∀ y : Y, (∃ x : X, f x = y ∧ x ∉ U) →
      topologicalKrullDim {x : X // f x = y ∧ x ∉ U} < d)


