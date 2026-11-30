-- Prove2me | Definitions.hex_f4.hex_75.Def_actuarial_cxPanjerA
-- name    : actuarial_cxPanjerA
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T13:52:34.431958+00:00
-- url     : https://prove2.me/theorems/f4752472-89df-46fe-9ad8-deac2918ef24
-- title:
--   Panjer adjustment with mass at zero: cxPanjerA
-- statement:
--   Panjer (a,b,0) count coefficient for Bernoulli frequency with p0 positive. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   a=-p_1/p_0
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 393. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 21, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; H. H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796. Parent topic: Compound aggregate risk: convolution and probability generating functions, zero claim severity mass, first two moments and (a,b,0) Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def cxPanjerA (p0 p1 : ℝ) : ℝ := -p1/p0

end ActuarialValuation


