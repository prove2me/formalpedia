-- Prove2me | Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
-- name    : StableMatchingBounds_Preliminaries_FiniteEntropy
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:41:39.024618+00:00
-- url     : https://prove2.me/theorems/498b4d0b-c2c2-5d8b-963e-fd663729f659
-- title:
--   Natural-log entropy of a finitely supported mass function
-- statement:
--   Defines finiteEntropy as the finite sum of $-p(a)\log p(a)$ over the support of a probability mass function. Real mass and natural logarithms are used. The finite support witness lets this entropy be applied to conditional boundary distributions.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/FiniteEntropy.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/FiniteEntropy.lean#L13-L16
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic

open scoped ENNReal

namespace StableMatchingBounds

/-- 有限な台を持つ確率質量関数の Shannon エントロピー。 -/
noncomputable def finiteEntropy {α : Type*} (p : PMF α)
    (hFinite : p.support.Finite) : ℝ :=
  ∑ a ∈ hFinite.toFinset, Real.negMulLog (p a).toReal

end StableMatchingBounds


