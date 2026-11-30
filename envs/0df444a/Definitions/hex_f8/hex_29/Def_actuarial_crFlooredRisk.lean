-- Prove2me | Definitions.hex_f8.hex_29.Def_actuarial_crFlooredRisk
-- name    : actuarial_crFlooredRisk
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T11:29:48.437442+00:00
-- url     : https://prove2.me/theorems/f829e2ca-c97f-4f37-829a-9bd09b116554
-- title:
--   Stop-loss risk comparison and limitations of floored risk principles: crFlooredRisk
-- statement:
--   Nonnegative floor applied to robust risk capital, which generally destroys cash translation invariance.
--
--   Mathematical relation:
--
--   $$
--   max 0 (crScenarioRisk p q X)
--   $$
--   This is an original derived actuarial definition with explicit cashflow timing and mathematical domain.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 22, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://doi.org/10.1111/1467-9965.00068. The proposed model is rooted in Promislow chapter 22. The target Lean identity is an original derivation, not a verbatim published result. Published source page 412 gives the actuarial risk assessment chapter context; the Lean statement is an original derived target.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_9b.hex_9f.Def_actuarial_crScenarioRisk

namespace ActuarialValuation

noncomputable def crFlooredRisk {n : ℕ} (p q X : Fin n→ℝ) : ℝ := max 0 (crScenarioRisk p q X)

end ActuarialValuation


