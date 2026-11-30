-- Prove2me | Definitions.hex_1a.hex_ae.Def_SourceProof_75de1a4ad84998f16dc51f8a
-- name    : SourceProof_75de1a4ad84998f16dc51f8a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:48:33.236861+00:00
-- url     : https://prove2.me/theorems/1aae9281-dd8e-4c0f-88f8-d8a5bd30be36
-- title:
--   Source proof: central Moment fun two mul gaussian Real
-- statement:
--   This module preserves the source proof of central Moment fun two mul gaussian Real in the Moment development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/Moment.lean#L142-L145

import Definitions.hex_ee.hex_66.Def_SourceProof_76a6083be786724fac218630_BM8fd8dc52
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real


@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

theorem _root_.Prove2MeSourceProof.h_75de1a4ad84998f16dc51f8a (μ : ℝ) (σ : ℝ≥0) (n : ℕ) :
    centralMoment (fun x ↦ x) (2 * n) (gaussianReal μ (σ^2))
    = σ ^ (2 * n) * Nat.doubleFactorial (2 * n - 1) :=
  _root_.Prove2MeSourceProof.h_76a6083be786724fac218630 ..
end ProbabilityTheory


