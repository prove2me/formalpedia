-- Prove2me | Definitions.hex_1c.hex_c1.Def_actuarial_cm1CashflowPV
-- name    : actuarial_cm1CashflowPV
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T21:32:32.63174+00:00
-- url     : https://prove2.me/theorems/1cc13170-5404-4d23-a9fa-7c7250e5438d
-- title:
--   General cashflows and loan balances: cm1CashflowPV
-- statement:
--   General discounted end-year cashflow value which unifies annuity, loan and bond valuation. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   V_c(i)=\sum_{k<n}c_k/(1+i)^{k+1}
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 4. Institute and Faculty of Actuaries, CM1 2026 syllabus, Sections 1–2, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; CM1_new_formula.pdf (user study notes), pages 1–4; standard actuarial financial mathematics and Redington local immunisation. Parent topic: CM1 financial mathematics: compound rates, annuity-certain, loan amortisation, bond discounting, duration, convexity and local Redington immunisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_48.hex_4c.Def_actuarial_cm1Discount

namespace ActuarialValuation

noncomputable def cm1CashflowPV (c : ℕ → ℝ) (n : ℕ) (i : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, c k * cm1Discount i (k+1)

end ActuarialValuation


