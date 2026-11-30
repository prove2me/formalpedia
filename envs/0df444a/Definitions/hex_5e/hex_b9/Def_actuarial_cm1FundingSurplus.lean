-- Prove2me | Definitions.hex_5e.hex_b9.Def_actuarial_cm1FundingSurplus
-- name    : actuarial_cm1FundingSurplus
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T22:45:41.897021+00:00
-- url     : https://prove2.me/theorems/5eb9cdf8-29c0-41b5-9fdc-30a372bc8ba6
-- title:
--   DC contribution accumulation and matching: cm1FundingSurplus
-- statement:
--   Funding surplus in money at retirement compares accumulated contributions with actuarial annuity capital value. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   \Delta=A_n-L_{\rm CARE}
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_d1.hex_69.Def_actuarial_cm1CARELiability
import Definitions.hex_d3.hex_c4.Def_actuarial_cm1DCFund

namespace ActuarialValuation

noncomputable def cm1FundingSurplus (salary revalue terminalGrowth : ℕ → ℝ) (n : ℕ) (accrual annuity rate : ℝ) : ℝ := cm1DCFund salary terminalGrowth n rate - cm1CARELiability salary revalue n accrual annuity

end ActuarialValuation


