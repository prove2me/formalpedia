-- Prove2me | Definitions.hex_ee.hex_00.Def_actuarial_pen9RequiredContribution
-- name    : actuarial_pen9RequiredContribution
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T11:31:33.063846+00:00
-- url     : https://prove2.me/theorems/ee00d180-b3a0-4d4c-bb6b-b3eed9a0bec3
-- title:
--   Projected versus traditional unit credit and reserve recursion: pen9RequiredContribution
-- statement:
--   One-year normal pension contribution solving the actuarial reserve-balance identity. Exit PV includes its own one-year discount; activeProbability is the discounted active-survival factor, not a raw probability unless discounting is included. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   C=E[exit]+vp^aV_{t+1}-V_t
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 290. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks, Chapter 9, Pension Mathematics (2009), https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A; IFRS Foundation, IAS 19 Employee Benefits, paragraphs 67–74, https://www.ifrs.org/issued-standards/list-of-standards/ias-19-employee-benefits/; Actuarial Standards Board, Unit Credit Actuarial Cost Method, https://www.actuarialstandardsboard.org/glossary/unit-credit-actuarial-cost-method/. Parent topic: Pension mathematics: salary-scale and final-average benefit accrual, replacement-ratio DC targets, withdrawal/death/service contingent EPVs, PUC versus TUC, and reserve financing. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/abs/actuarial-mathematics-for-life-contingent-risks/pension-mathematics/E935265B9EFB465A282DE1BD6254B67A

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def pen9RequiredContribution (reserve exitPV activeProbability nextReserve : ℝ) : ℝ := exitPV+activeProbability*nextReserve-reserve

end ActuarialValuation


