-- Prove2me | Definitions.hex_e9.hex_1a.Def_actuarial_pgSeverityMean
-- name    : actuarial_pgSeverityMean
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T15:47:46.223623+00:00
-- url     : https://prove2.me/theorems/e91a0381-bfe5-435f-85f0-0bacb215d22f
-- title:
--   Aggregate moments, solvency and recursive valuation: pgSeverityMean
-- statement:
--   Severity first moment. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \text{Severity first moment.}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def pgSeverityMean (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k+1), (j:ℝ)*f j

end ActuarialValuation


