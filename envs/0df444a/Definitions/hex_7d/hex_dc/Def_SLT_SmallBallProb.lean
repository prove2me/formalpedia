-- Prove2me | Definitions.hex_7d.hex_dc.Def_SLT_SmallBallProb
-- name    : SLT_SmallBallProb
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:28:23.158619+00:00
-- url     : https://prove2.me/theorems/7ddcd750-bc8b-5a43-bf36-f330eb0b51c1
-- title:
--   Small Ball Prob
-- statement:
--   Definitions and structural lemmas for Small Ball Prob, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SmallBallProb.lean

import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Density
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace SmallBallProbability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
end SmallBallProbability


