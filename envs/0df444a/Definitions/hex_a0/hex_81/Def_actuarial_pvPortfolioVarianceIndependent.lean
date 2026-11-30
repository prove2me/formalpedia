-- Prove2me | Definitions.hex_a0.hex_81.Def_actuarial_pvPortfolioVarianceIndependent
-- name    : actuarial_pvPortfolioVarianceIndependent
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T10:15:05.956989+00:00
-- url     : https://prove2.me/theorems/a081baf4-3de1-48e0-8461-c455031e2d09
-- title:
--   Equivalence premiums and loss variance: pvPortfolioVarianceIndependent
-- statement:
--   Under separately justified pairwise independence the portfolio variance equals the sum of individual variances.
--
--   Mathematical relation:
--
--   $$
--   ∑ i ∈ Finset.range n, individualVariance i
--   $$
--   This is an original derived actuarial definition with explicit cashflow timing and mathematical domain.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 15 and 16, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.soa.org/globalassets/assets/files/edu/fall2006webcatalog.pdf. Published source page 235 of Promislow's 2015 edition provides the thematic mathematical context. The target Lean identity is an original derivation, not a verbatim published result.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def pvPortfolioVarianceIndependent (individualVariance : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, individualVariance i

end ActuarialValuation


