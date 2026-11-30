-- Prove2me | Definitions.hex_2f.hex_80.Def_actuarial_c_secondMass
-- name    : actuarial_c_secondMass
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-12T19:26:48.981459+00:00
-- url     : https://prove2.me/theorems/2f805c00-98dd-4dbb-ae23-e4602255ab01
-- title:
--   separate death-event second moment
-- statement:
--   separate death-event second moment.
--
--   Mathematical relation:
--
--   $$
--   \sum_{j=0}^{h-1}v^{2(j+1)}b_j^2p_j
--   $$
--
--   For this statement, the yearly death event, valuation origin and life-law normalisation follow the stated hypotheses. Death benefits are settled at the end of the policy year, whereas a maturity amount is payable at its anniversary. Every formula represents a currently open formal obligation unless it is a definition.
-- source:
--   Original derived finite life-contingency specification; S. David Promislow (2015), Fundamentals of Actuarial Mathematics, 3rd edition, Chapter 5, Section 5.2, benefit random present value as context, printed p. 62. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml. The cited material establishes actuarial context and payment conventions. This particular finite Lean declaration is not a verbatim published theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialAssurances

noncomputable def secondMass (h : ℕ) (v : ℝ) (b p : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range h, v^(2*(j+1))*(b j)^2*p j
end ActuarialAssurances


