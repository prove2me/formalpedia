-- Prove2me | Definitions.hex_d2.hex_c4.Def_SourceProof_acdc5e11b91fe780f975aa64
-- name    : SourceProof_acdc5e11b91fe780f975aa64
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:14:01.189338+00:00
-- url     : https://prove2.me/theorems/d2c43687-7a6c-4822-987b-05d3b640fb69
-- title:
--   Source proof: covering Number lt top
-- statement:
--   This module preserves the source proof of covering Number lt top in the Covering Exponent development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/MetricSpace/CoveringExponent.lean#L48-L58

import Definitions.hex_d0.hex_27.Def_BrownianMotion_P2MCompat_Mathlib_Topology_MetricSpace_CoveringExponent_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Sets with bounded covering exponent

A property of sets in a pseudoemetric space that bounds the growth of their covering numbers as the
radius of the balls goes to zero.
This will be used in the proof of the Kolmogorov-Chentsov theorem, that gives a sufficient condition
for a stochastic process to have a modification with Hölder continuous paths.

## Main definitions

* `HasCoveringExponent A c d` : a set `A` in a pseudoemetric space has bounded covering number with
  constant `c` and exponent `d` if it has finite diameter and for all `ε ∈ (0, diam(A)]`,
  the covering number of `A` at scale `ε` is bounded by `c * ε^{-d}`.

## Main statements

* `HasCoveringExponent.subset`: if `A` has bounded covering exponent with constant `c` and
  exponent `d`, then any subset of `A` has bounded covering exponent with constant `2^d * c` and
  exponent `d`.

-/

@[expose] public section

open scoped ENNReal NNReal

namespace Metric

variable {T : Type*} [PseudoEMetricSpace T] {A B : Set T} {c : ℝ≥0∞} {ε : ℝ≥0} {d : ℝ}

namespace HasCoveringExponent
theorem _root_.Prove2MeSourceProof.h_acdc5e11b91fe780f975aa64 (h : HasCoveringExponent A c d) (hε_ne : ε ≠ 0)
    (hc : c ≠ ∞) (hd : 0 ≤ d) :
    coveringNumber ε A < ⊤ := by
  by_cases hε_le : ε ≤ Metric.ediam A
  · suffices (coveringNumber ε A : ℝ≥0∞) < ∞ by norm_cast at this
    calc (coveringNumber ε A : ℝ≥0∞)
    _ ≤ c * (ε : ℝ≥0∞)⁻¹ ^ d := h.coveringNumber_le _ hε_le
    _ < ∞ := by finiteness
  · calc coveringNumber ε A
    _ ≤ 1 := coveringNumber_le_one_of_ediam_le (not_le.mp hε_le).le
    _ < ⊤ := by simp
end HasCoveringExponent

end Metric


