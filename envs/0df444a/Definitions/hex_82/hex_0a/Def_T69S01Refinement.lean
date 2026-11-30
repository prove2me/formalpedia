-- Prove2me | Definitions.hex_82.hex_0a.Def_T69S01Refinement
-- name    : T69S01Refinement
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:22:05.001709+00:00
-- url     : https://prove2.me/theorems/820aca83-eb68-576e-9da3-9c1f8663d6c4
-- title:
--   Admissible arbitrary posterior laws and binary Bayes accuracy
-- statement:
--   Admissibility specifies a probability measure on ℝ supported almost everywhere on [0,1], its mean, and its centered second moment. Binary accuracy and refinement gain are defined by Bochner integration and the binary Bayes rule.
-- source:
--   TradeCatLabs research event S01:v2:20261129T060115Z:01 (P06v220261129T055945Z01-S01v220261129T060115Z01.jsonl, line 2); Git revision 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Real.Basic

/-!
For an arbitrary probability measure on [0,1], `q` is its coarse posterior mean
and `v` is its variance. `binaryGain` is the change in Bayes accuracy for the
two labels. The main statement below is intentionally an open theorem: it
quantifies over all probability measures, and includes attainment of the exact
bound by an admissible measure.
-/

namespace MinimumBinaryRefinement

open MeasureTheory

/-- The admissibility conditions for a posterior distribution with given first
and centered second moments. Support is an almost-everywhere condition, not a
finite-support restriction. -/
def Admissible (μ : Measure ℝ) (q v : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) ∧
  Integrable (fun x : ℝ => x) μ ∧
  Integrable (fun x : ℝ => (x - q) ^ 2) μ ∧
  (∫ x, x ∂μ) = q ∧
  (∫ x, (x - q) ^ 2 ∂μ) = v

/-- Mean optimal binary-label accuracy after refinement. -/
noncomputable def refinedAccuracy (μ : Measure ℝ) : ℝ :=
  ∫ x, max x (1 - x) ∂μ

/-- Optimal binary-label accuracy before refinement. -/
def coarseAccuracy (q : ℝ) : ℝ := max q (1 - q)

/-- Expected Bayes-accuracy gain from the posterior refinement. -/
noncomputable def binaryGain (μ : Measure ℝ) (q : ℝ) : ℝ :=
  refinedAccuracy μ - coarseAccuracy q


end MinimumBinaryRefinement


