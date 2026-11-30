-- Prove2me | Definitions.hex_c4.hex_99.Def_actuarial_ipCompoundPGF
-- name    : actuarial_ipCompoundPGF
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T17:58:57.243984+00:00
-- url     : https://prove2.me/theorems/c4996891-e123-4b91-bf8b-d1eeaec5386e
-- title:
--   Probability generating functions, mass normalisation and zero atoms: ipCompoundPGF
-- statement:
--   Actual aggregate series. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   g_k=\sum_{n=0}^{\infty}p_n(f^{*n})_k,\quad g_0=G_N(f_0)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer (1981), Recursive Evaluation of a Family of Compound Distributions, https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results, https://doi.org/10.1017/S0515036100006802; Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 21. Parent topic: Poisson and geometric count laws, infinite frequency-severity convolution, analytic probability generating functions and corrected aggregate recursions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/abstract/recursive-evaluation-family-compound-distributions

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_75.hex_d2.Def_actuarial_ipCompound

namespace ActuarialValuation

noncomputable def ipCompoundPGF (p f : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, ipCompound p f k*z^k

end ActuarialValuation


