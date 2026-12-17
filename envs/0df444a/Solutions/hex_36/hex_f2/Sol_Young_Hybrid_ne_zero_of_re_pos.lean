-- Prove2me | solution 1 for Young.Hybrid.ne_zero_of_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:34:59.848031+00:00
-- url     : https://prove2.me/submissions/e954a895-cdbd-486a-85a9-5f0da7cc70af

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid














/-! ### The gamma factor and its size -/















end Young.Hybrid



open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

theorem solution {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl; simp at hz
