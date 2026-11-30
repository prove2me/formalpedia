-- Prove2me | Definitions.hex_c2.hex_34.Def_actuarial_pvDownsideExcess
-- name    : actuarial_pvDownsideExcess
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T10:15:15.283318+00:00
-- url     : https://prove2.me/theorems/c234d615-37de-4720-b87e-f3adcb5704c5
-- title:
--   Actual loss distribution and percentile premium adequacy: pvDownsideExcess
-- statement:
--   The insurance shortfall is the nonnegative excess of benefits over available premium income in a realised scenario.
--
--   Mathematical relation:
--
--   $$
--   max (benefit-receipts) 0
--   $$
--   This is an original derived actuarial definition with explicit cashflow timing and mathematical domain.
-- source:
--   Original derived actuarial mathematics inspired by Promislow (2015), chapters 15 and 16, published book reference https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/; supporting published actuarial reference https://www.soa.org/globalassets/assets/files/edu/fall2006webcatalog.pdf. Published source page 235 of Promislow's 2015 edition provides the thematic mathematical context. The target Lean identity is an original derivation, not a verbatim published result.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def pvDownsideExcess (benefit receipts : ℝ) : ℝ := max (benefit-receipts) 0

end ActuarialValuation


