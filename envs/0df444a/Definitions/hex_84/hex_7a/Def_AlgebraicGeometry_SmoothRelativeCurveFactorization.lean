-- Prove2me | Definitions.hex_84.hex_7a.Def_AlgebraicGeometry_SmoothRelativeCurveFactorization
-- name    : AlgebraicGeometry_SmoothRelativeCurveFactorization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:10.241798+00:00
-- url     : https://prove2.me/theorems/847a4ee0-931f-50f2-ab3d-15f3d6958a28
-- title:
--   The projection $\mathbb A^{d+2}_S\to\mathbb A^{d+1}_S$
-- statement:
--   For a scheme $S$ and $d\in\mathbb N$, `affineCurveProjection S d` is the projection $\mathbb A^{d+2}_S\to\mathbb A^{d+1}_S$ forgetting the first coordinate (variables indexed by $\mathrm{Fin}(d+2)$, the target's variable $i$ going to $i+1$). It is the relative affine line over $\mathbb A^{d+1}_S$.
--
--   **Formalization Note.** The index types are lifted to the universe of $S$ (`ULift (Fin n)`).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 37.21 (tag 054L): a smooth morphism is locally étale over an affine space, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The projection $\mathbb A^{d+2}_S\to\mathbb A^{d+1}_S$ -/

set_option autoImplicit false

universe u

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

/-- The projection from affine `(d + 2)`-space to affine `(d + 1)`-space over `S` forgetting the first coordinate. -/
noncomputable def affineCurveProjection (S : Scheme.{u}) (d : ℕ) :
    𝔸(ULift.{u} (Fin (d + 2)); S) ⟶ 𝔸(ULift.{u} (Fin (d + 1)); S) :=
  AffineSpace.reindex (fun i : ULift.{u} (Fin (d + 1)) => ULift.up i.down.succ) S

end AlgebraicGeometry


