-- Prove2me | Definitions.hex_6b.hex_7c.Def_actuarial_cm1MortalityProfit
-- name    : actuarial_cm1MortalityProfit
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T21:52:51.861987+00:00
-- url     : https://prove2.me/theorems/6b7cdb3f-b6f4-4edd-aca3-8909e5a79da1
-- title:
--   Prospective reserve and mortality profit: cm1MortalityProfit
-- statement:
--   A simple single-period mortality profit compares expected and actual deaths times death strain. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   M=(d^{\rm exp}-d^{\rm actual})DSAR
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 9. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def cm1MortalityProfit (expectedDeaths actualDeaths strain : ℝ) : ℝ :=
  (expectedDeaths - actualDeaths) * strain

end ActuarialValuation


