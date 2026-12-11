-- Prove2me | Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
-- name    : StableMatchingBounds_GeometricBenchmark_Independent
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:30:27.674861+00:00
-- url     : https://prove2.me/theorems/db1dc8fc-45a9-5b20-9d9b-aa5b4f057db7
-- title:
--   Independent geometric log model and its benchmark
-- statement:
--   Defines geometricLogExpectation for $0<x<1$ by integrating $\log(1+G_1+G_2)$ for two independent geometric draws on the nonnegative integers. The definition is totalized outside the open unit interval. geometricBenchmarkC0 is the real series used for the average of that model over a uniform priority.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L14-L19, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L22-L24
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 成功確率 `x` を固定したときの `log (1 + G₁ + G₂)` の期待値。 -/
noncomputable def geometricLogExpectation (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo (0 : ℝ) 1 then
    let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (μ.prod μ)[fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))]
  else 0

/-- 原稿の幾何分布ベンチマーク `C₀`。 -/
noncomputable def geometricBenchmarkC0 : ℝ :=
  ∑' k : ℕ, 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))

end StableMatchingBounds


