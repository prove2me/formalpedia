-- Prove2me | Definitions.hex_15.hex_ca.Def_actuarial_cxConvolution
-- name    : actuarial_cxConvolution
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T13:51:13.064496+00:00
-- url     : https://prove2.me/theorems/15ca2f46-6b4c-4a38-9b45-a763231ee847
-- title:
--   Finite count, severity and convolution transforms: cxConvolution
-- statement:
--   Full zero-inclusive discrete convolution of two severity probability masses. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   h_k=Σ_{j=0}^k f_jg_{k-j}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 393. S. David Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 21, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; H. H. Panjer, Recursive Evaluation of a Family of Compound Distributions (1981), https://doi.org/10.1017/S0515036100006796. Parent topic: Compound aggregate risk: convolution and probability generating functions, zero claim severity mass, first two moments and (a,b,0) Panjer recurrence. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def cxConvolution (f g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k+1), f j * g (k-j)

end ActuarialValuation


