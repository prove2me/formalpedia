-- Prove2me | Definitions.hex_71.hex_06.Def_actuarial_c_inc
-- name    : actuarial_c_inc
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-12T19:21:55.053565+00:00
-- url     : https://prove2.me/theorems/71062759-c498-4ed8-b23e-c6f140f2fe70
-- title:
--   increasing death benefit
-- statement:
--   increasing death benefit.
--
--   Mathematical relation:
--
--   $$
--   b_j=j+1
--   $$
--
--   For this statement, the yearly death event, valuation origin and life-law normalisation follow the stated hypotheses. Death benefits are settled at the end of the policy year, whereas a maturity amount is payable at its anniversary. Every formula represents a currently open formal obligation unless it is a definition.
-- source:
--   Original derived finite life-contingency specification; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, 3rd edition, Chapter 5, Section 5.2, variable death-benefit vector, printed p. 62. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml. The cited material establishes actuarial context and payment conventions. This particular finite Lean declaration is not a verbatim published theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialAssurances

noncomputable def inc (j : ℕ) : ℝ := (j+1 : ℕ)
end ActuarialAssurances


