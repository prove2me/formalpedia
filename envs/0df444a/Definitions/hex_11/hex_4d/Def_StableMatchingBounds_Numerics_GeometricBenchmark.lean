-- Prove2me | Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
-- name    : StableMatchingBounds_Numerics_GeometricBenchmark
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:41:28.21782+00:00
-- url     : https://prove2.me/theorems/114dc625-1e0d-5220-99af-d74d0ef7dbc9
-- title:
--   Rational certificates for $C_0$ and logarithmic thresholds
-- statement:
--   Defines geometricBenchmarkUpperCertificate from finitely many rational logarithm approximations and a remainder bound, and logThresholdLowerCertificate for the threshold arguments. Exact comparisons between these certificates establish a strict margin without floating-point evaluations.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/GeometricBenchmark.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/GeometricBenchmark.lean#L186-L190, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/GeometricBenchmark.lean#L193-L195
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation

open Filter Topology Asymptotics

namespace StableMatchingBounds

/-- 付録Bの `Q₀`。最初の 24 項を有理数で抑え、残差の上界を加える。 -/
def geometricBenchmarkUpperCertificate : ℚ :=
  (∑ k ∈ Finset.range 24,
    2 / ((k : ℚ) + 3) * logApproxUpper 6 (1 + 1 / ((k : ℚ) + 1))) +
    101 / 1300

/-- 付録Bの `D(b)`。`log 2` と `log (b / 2)` の有理数下界を足す。 -/
def logThresholdLowerCertificate (b : ℚ) : ℚ :=
  logApproxLower 6 2 + logApproxLower 6 (b / 2)

end StableMatchingBounds


