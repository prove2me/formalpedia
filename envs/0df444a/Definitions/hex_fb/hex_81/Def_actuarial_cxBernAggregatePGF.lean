-- Prove2me | Definitions.hex_fb.hex_81.Def_actuarial_cxBernAggregatePGF
-- name    : actuarial_cxBernAggregatePGF
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T13:52:06.267012+00:00
-- url     : https://prove2.me/theorems/fb81bfea-a310-4908-82c9-5a9060415a9c
-- title:
--   Bernoulli claim counts, zero claims and aggregate moments: cxBernAggregatePGF
-- statement:
--   Compound Bernoulli probability generating function, explicitly retaining count-zero and size-zero contributions. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   G_S(z)=p_0+p_1 G_X(z)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 393. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 21, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; H. H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796. Parent topic: Compound aggregate risk: convolution and probability generating functions, zero claim severity mass, first two moments and (a,b,0) Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_69.hex_60.Def_actuarial_cxPGF

namespace ActuarialValuation

noncomputable def cxBernAggregatePGF (p0 p1 : ℝ) (f : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ := p0+p1*cxPGF f n z

end ActuarialValuation


