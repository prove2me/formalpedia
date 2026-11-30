-- Prove2me | Definitions.hex_54.hex_5b.Def_actuarial_pen9AnnualExitPV
-- name    : actuarial_pen9AnnualExitPV
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T11:30:52.864721+00:00
-- url     : https://prove2.me/theorems/545bcbc0-700e-4c93-92e1-c57c9f7bc439
-- title:
--   Service-table exits, survivor and deferred benefits: pen9AnnualExitPV
-- statement:
--   Aggregate exit-benefit present value over a finite service horizon; event probabilities may already combine active survival and each decrement. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   EPV_n=\sum_{t<n}p_t v_t B_t
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def pen9AnnualExitPV (eventProb discount benefit : ℕ → ℝ) (years : ℕ) : ℝ := ∑ t ∈ Finset.range years, eventProb t * discount t * benefit t

end ActuarialValuation


