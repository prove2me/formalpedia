-- Prove2me | Definitions.hex_17.hex_b6.Def_actuarial_cm1ExpectedExpensePV
-- name    : actuarial_cm1ExpectedExpensePV
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T21:51:07.229145+00:00
-- url     : https://prove2.me/theorems/17b6c7fa-57cf-4128-ab68-a2a49bebbd66
-- title:
--   Gross premium equivalence: cm1ExpectedExpensePV
-- statement:
--   Expected present value of acquisition and ongoing expenses under the same time and probability basis. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   E=\sum_{t<N}e_t v_t p_t
--   $$
-- source:
--   Original derived formalisation, CM1_new_formula.pdf page 8. Institute and Faculty of Actuaries, CM1 2026 syllabus, Section 4, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf; Dickson, Hardy and Waters (2009), chapters 7 and 11, Emerging costs for traditional life insurance, https://doi.org/10.1017/CBO9780511800146.012; CM1_new_formula.pdf (user study notes), pages 8–11. Parent topic: CM1 prospective/retrospective life reserves, financial profit signatures, projected cashflow models, unit-linked non-unit zeroisation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def cm1ExpectedExpensePV (expense discount probability : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, expense t * discount t * probability t

end ActuarialValuation


