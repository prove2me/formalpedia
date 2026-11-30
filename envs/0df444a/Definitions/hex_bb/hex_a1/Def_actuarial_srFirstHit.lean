-- Prove2me | Definitions.hex_bb.hex_a1.Def_actuarial_srFirstHit
-- name    : actuarial_srFirstHit
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T18:00:05.325986+00:00
-- url     : https://prove2.me/theorems/bba1470e-4371-4040-a7a5-88eb9f23c974
-- title:
--   Embedded Poisson-arrival capital paths and first-passage partition: srFirstHit
-- statement:
--   First ruin at a specified arrival, with no earlier failure. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U_n=u+c\sum_{j<n}W_j-\sum_{j<n}Y_j
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. S. David Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 23, https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/ftoc.xhtml; Hanspeter Schmidli, Risk Theory (2017), https://link.springer.com/book/10.1007/978-3-319-72005-0; probability ruin bound overview https://www.mdpi.com/2227-9091/12/2/28. Parent topic: Actual compound-Poisson embedded arrival paths, measurable first ruin events, disjoint first-hit times, deficit and conditional stopped-exponential Lundberg bound. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/2227-9091/12/2/28

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_c2.hex_5a.Def_actuarial_srRuinAt

namespace ActuarialValuation

def srFirstHit {Ω : Type*} (u c : ℝ) (W Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Prop := srRuinAt u c W Y n ω ∧ ∀ j : ℕ, j<n → ¬srRuinAt u c W Y j ω

end ActuarialValuation


