-- Prove2me | Definitions.hex_d3.hex_c4.Def_actuarial_cm1DCFund
-- name    : actuarial_cm1DCFund
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-09T22:44:47.693923+00:00
-- url     : https://prove2.me/theorems/d3c476e8-6f94-4663-8b64-1f117ee3ffea
-- title:
--   DC contribution accumulation and matching: cm1DCFund
-- statement:
--   DC fund accumulated from annual proportional salary contributions at a fixed contribution rate. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived CM1 mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   A_n=cF_n
--   $$
-- source:
--   Original derived result. Dickson, Hardy and Waters (2009), Pension Mathematics, Chapter 9, printed page 291, salary scale and benefit accrual. Dickson, Hardy and Waters, Actuarial Mathematics for Life Contingent Risks (2009), Chapter 9, salary scale and pension mathematics, https://doi.org/10.1017/CBO9780511800146; pension accrual formula and CARE benefits, https://api.pageplace.de/preview/DT0400.9781108787406_A49239377/preview-9781108787406_A49239377.pdf; IFoA CM1 2026 syllabus, https://actuaries.org.uk/media/yfnkmkbq/cm1_syllabus-2026-_final-proof.pdf. Parent topic: CM1 pension funding, salary scale projected unit credit, final salary, CARE and terminal value of defined contributions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c4.hex_98.Def_actuarial_cm1AccumulatedSalaryBase

namespace ActuarialValuation

noncomputable def cm1DCFund (salary terminalGrowth : ℕ → ℝ) (n : ℕ) (contributionRate : ℝ) : ℝ := contributionRate * cm1AccumulatedSalaryBase salary terminalGrowth n

end ActuarialValuation


