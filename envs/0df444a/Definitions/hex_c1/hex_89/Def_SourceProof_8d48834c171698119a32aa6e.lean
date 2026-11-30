-- Prove2me | Definitions.hex_c1.hex_89.Def_SourceProof_8d48834c171698119a32aa6e
-- name    : SourceProof_8d48834c171698119a32aa6e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:32:34.622864+00:00
-- url     : https://prove2.me/theorems/c1895853-f3ac-4b3f-be66-3321c3d9e504
-- title:
--   Source proof: subset
-- statement:
--   This module preserves the source proof of subset in the Covering Exponent development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/MetricSpace/CoveringExponent.lean#L65-L82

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
theorem _root_.Prove2MeSourceProof.h_8d48834c171698119a32aa6e (h : HasCoveringExponent A c d) (hBA : B ⊆ A) (hd : 0 ≤ d) :
    HasCoveringExponent B (2 ^ d * c) d where
  ediam_lt_top := by grw [hBA, h.ediam_lt_top]
  coveringNumber_le ε hε_le :=
    calc (coveringNumber ε B : ℝ≥0∞)
    _ ≤ coveringNumber (ε / 2) A := mod_cast coveringNumber_subset_le hBA
    _ ≤ c * (ε / 2 : ℝ≥0∞)⁻¹ ^ d := by
      replace h := h.coveringNumber_le (ε / 2) ?_
      · simpa using h
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_div,
          ENNReal.coe_ofNat]
        calc (ε / 2 : ℝ≥0∞) ≤ ε := ENNReal.half_le_self
        _ ≤ Metric.ediam B := hε_le
        _ ≤ Metric.ediam A := Metric.ediam_mono hBA
    _ = 2 ^ d * c * (ε : ℝ≥0∞)⁻¹ ^ d := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), inv_inv,
        ENNReal.mul_rpow_of_nonneg _ _ hd]
      ring
end HasCoveringExponent

end Metric


