-- Prove2me | solution 1 for LevyStochCalc.exists_bound_fderiv_fderiv_cutoffFun
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:04:42.634256+00:00
-- url     : https://prove2.me/submissions/f446e383-9449-4703-afd7-67478a1a0b22

import Definitions.hex_3f.hex_a3.Def_SourceProof_05b52d6373160625930b090a

import Definitions.hex_99.hex_a7.Def_LevyStochCalc_Brownian_ItoCutoff_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Itô's formula for a twice continuously differentiable function

Multiplying `f` by a smooth box cutoff leaves it, together with its first two derivatives,
unchanged on a cube and makes them bounded and uniformly continuous. Along a path stopped before
it leaves that cube the two functions therefore give the same integrands, and the local property
of the Itô integral transfers the stochastic terms.

## Main statements

* `LevyStochCalc.cutoffFun` — the cut-off function.
* `LevyStochCalc.fderiv_cutoffFun` — its first two derivatives agree with `f`'s on the cube.
* `LevyStochCalc.Brownian.Ito.IsVectorItoVersion.itoFormula_of_contDiff` — Itô's formula for a
  twice continuously differentiable function, with no bound on its derivatives.
-/

namespace LevyStochCalc

open scoped Topology

section Cutoff

variable {n : ℕ}

theorem _root_.solution {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {k : ℝ}
    (hk : 0 < k) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ (cutoffFun f k)) z‖ ≤ K₂ := by
  first
  | exact Prove2MeSourceProof.h_05b52d6373160625930b090a
  | apply Prove2MeSourceProof.h_05b52d6373160625930b090a <;> assumption

