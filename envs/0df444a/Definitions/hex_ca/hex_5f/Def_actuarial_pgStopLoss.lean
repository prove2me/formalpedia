-- Prove2me | Definitions.hex_ca.hex_5f.Def_actuarial_pgStopLoss
-- name    : actuarial_pgStopLoss
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T15:47:29.842982+00:00
-- url     : https://prove2.me/theorems/ca5ff369-d2ab-4d67-8777-86c5deac9ae1
-- title:
--   Aggregate moments, solvency and recursive valuation: pgStopLoss
-- statement:
--   Finite-horizon expected excess-of-loss retained-portfolio cost under the actual random-sum distribution. The exact assumptions, units and boundary conventions are recorded separately in the formal statement.
--
--   Mathematical relation:
--
--   $$
--   \begin{aligned}\text{Finite-horizon expected excess-of-loss retained-portfolio cost} \\ \text{under the actual random-sum distribution.}\end{aligned}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 397. Harry H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results on Recursive Evaluation of Compound Distributions, https://doi.org/10.1017/S0515036100006802; S. D. Promislow, Fundamentals of Actuarial Mathematics (2015), chapter 21. Parent topic: Finite-support Panjer counting law, severity convolution powers, aggregate distribution by genuine random-sum weights and corrected zero-severity Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/recursive-evaluation-of-a-family-of-compound-distributions/BD6628F3853600A8F79C6A45E92938CB

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b8.hex_85.Def_actuarial_pgAggregate

namespace ActuarialValuation

noncomputable def pgStopLoss (p f : ℕ → ℝ) (m k : ℕ) (retention : ℝ) : ℝ := ∑ j ∈ Finset.range (k+1), pgAggregate p f m j * max 0 ((j:ℝ)-retention)

end ActuarialValuation


