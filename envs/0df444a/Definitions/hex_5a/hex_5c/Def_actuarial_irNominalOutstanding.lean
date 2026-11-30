-- Prove2me | Definitions.hex_5a.hex_5c.Def_actuarial_irNominalOutstanding
-- name    : actuarial_irNominalOutstanding
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T19:00:44.948881+00:00
-- url     : https://prove2.me/theorems/5a5c4622-b8b5-404d-8938-5b268b56ee3b
-- title:
--   Average-cost-per-claim projection and reserve reconciliation: irNominalOutstanding
-- statement:
--   Re-inflated outstanding payment at a forecast calendar-year price index. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   U_i=N_i^{\text{ult}}A_i^{\text{ult}},\quad R_i=U_i-P_i
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 382. Institute and Faculty of Actuaries, High-level Methods for Incorporating Changing Inflation into Claims Reserve Estimates, https://vle.actuaries.org.uk/pluginfile.php/168696/mod_resource/content/1/Reserving%20During%20Volatile%20Inflation%20v1.9.pdf; IFoA Claims Reserving report, https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf. Parent topic: Inflation-adjusted incremental triangle with calendar-year indices, de-inflation, development and reinflation; claim-frequency and average-cost ultimate reserve reconciliation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.actuaries.org.uk/system/files/documents/pdf/0353-0413.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a5.hex_19.Def_actuarial_irReinflate

namespace ActuarialValuation

noncomputable def irNominalOutstanding (realFuture futureIndex baseIndex : ℝ) : ℝ := irReinflate realFuture futureIndex baseIndex

end ActuarialValuation


