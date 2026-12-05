-- Prove2me | Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
-- name    : AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:18.910707+00:00
-- url     : https://prove2.me/theorems/f39b993a-c8d5-5b61-9806-1eb1cfc4e253
-- title:
--   Morphisms of pure relative dimension $d$
-- statement:
--   A morphism of schemes $f:X\to Y$ **has relative dimension $d$** if it is locally of finite type and, for every point $y\in Y$, every irreducible component of the fibre $X_y$ has Krull dimension $d$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Definition 29.30.1 (tag 02NJ), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_72.Def_AlgebraicGeometry_Scheme_MorphismLimitSituation_MorphismLimitSituation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Morphisms of pure relative dimension $d$ -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace AlgebraicGeometry.Scheme.Hom

/-- `f` is locally of finite type and every irreducible component of every fibre of `f` has topological Krull dimension `d`. -/
def HasRelativeDimension {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) : Prop :=
  LocallyOfFiniteType f ∧ ∀ (y : Y) (Z : irreducibleComponents (f.fiber y)),
    topologicalKrullDim (↥(Z.1 : Set (f.fiber y))) = (d : WithBot ℕ∞)

end AlgebraicGeometry.Scheme.Hom


