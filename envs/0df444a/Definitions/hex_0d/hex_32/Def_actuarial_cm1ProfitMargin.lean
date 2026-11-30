-- Prove2me | Definitions.hex_0d.hex_32.Def_actuarial_cm1ProfitMargin
-- name    : actuarial_cm1ProfitMargin
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T21:53:29.518598+00:00
-- url     : https://prove2.me/theorems/0d32d4a4-679e-4648-ba96-d95bf2804b81
-- title:
--   Projected profits and unit-linked funds: cm1ProfitMargin
-- statement:
--   The profit margin divides the present value of profits by the present value of premiums; a nonzero denominator is required. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   m=\operatorname{NPV}(\Pi)/\operatorname{NPV}(P)
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 10. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def cm1ProfitMargin (profitPV premiumPV : ℝ) : ℝ :=
  profitPV / premiumPV

end ActuarialValuation


