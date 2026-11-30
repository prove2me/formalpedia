-- Prove2me | Definitions.hex_91.hex_17.Def_actuarial_pfAttainedRate
-- name    : actuarial_pfAttainedRate
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T17:57:34.106975+00:00
-- url     : https://prove2.me/theorems/91170f42-2c9e-4e9c-b3de-1b879f654540
-- title:
--   Entry age, attained age and liability allocation: pfAttainedRate
-- statement:
--   Attained-age normal rate finances future service, excluding the accrued unit liability. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   r_{\text{entry}}=\frac{B_e}{P_e},\qquad L_x=B_x-r_{\text{entry}}P_x
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 7. Institute and Faculty of Actuaries, GN26 Pension Fund Terminology, §§4.5–4.9, https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-0.pdf; OECD Working Paper, Funding Rules and Actuarial Methods, §§74–76, https://www.oecd.org/content/dam/oecd/en/publications/reports/2006/10/funding-rules-and-actuarial-methods_g17a1941/274307371724.pdf; Actuarial Standards Board ASOP No.4, https://www.actuarialstandardsboard.org/asops/measuring-pension-obligations-determining-pension-plan-costs-contributions/. Parent topic: Entry age and attained age normal costs, aggregate and modified contributions, deficit amortisation and exact funding-surplus rollforward. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/gn26v2-0.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def pfAttainedRate (totalPV pastPV futurePayroll : ℝ) : ℝ := (totalPV-pastPV)/futurePayroll

end ActuarialValuation


