-- Prove2me | Definitions.hex_a6.hex_06.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveNormFibre
-- name    : WeilConjectures_PoincareDuality_TraceFKChartCurveNormFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:37.732277+00:00
-- url     : https://prove2.me/theorems/a6069195-f17c-59d3-9faa-54d24886803e
-- title:
--   The norm commutes with base change for a finite free algebra
-- statement:
--   Let $S$ be a finite free $R$-algebra and $A$ an $R$-algebra. For $x\in S$, the norm of $1\otimes x$ in $A\otimes_RS$ over $A$ is the image in $A$ of the norm of $x$ over $R$.
-- source:
--   Standard (determinant of a base-changed endomorphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Norm.Defs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm commutes with base change for a finite free algebra -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

theorem chartNorm_baseChange {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Module.Free R S] [Module.Finite R S] (x : S) :
    Algebra.norm A (1 ⊗ₜ[R] x : A ⊗[R] S) = algebraMap R A (Algebra.norm R x) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, ← Algebra.baseChange_lmul,
    LinearMap.det_baseChange]

end WeilConjectures.PoincareDuality.TraceFK


