-- Prove2me | Definitions.hex_e9.hex_e6.Def_actuarial_f_replacementTotalInstalment
-- name    : actuarial_f_replacementTotalInstalment
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-26T12:36:11.767992+00:00
-- url     : https://prove2.me/theorems/e9e61f00-fad7-43d4-b9fc-2aec8a1d1cab
-- title:
--   Replacement total instalment
-- statement:
--   Replacement total instalment models a guarantee that temporarily replaces the otherwise payable spouse amount. The formula specifies the actual due-date basis and contractual beneficiary or indexation conditions.
--
--   The defining or asserted relationship is:
--
--   $$
--   C^{\text{rep}}_t=C^{(1)}_t+C^{(2)}_t+C^S_t\mathbf1_{\{e_i(t)=0\}}+C^E_t
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §13.3.1, defined benefit pension plans begins at p. 204; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a0.hex_8c.Def_actuarial_f_memberTrancheOne
import Definitions.hex_da.hex_d8.Def_actuarial_f_memberTrancheTwo
import Definitions.hex_f7.hex_e9.Def_actuarial_f_replacementPayment

namespace ActuarialUnderpinsF
noncomputable def replacementTotalInstalment (h r g z i j t : ℕ)
    (a b c : ℕ → ℝ) (s : ℕ → ℕ → ℝ)
    (estate : ℕ → ℝ) (g0 g1 : ℕ → ℝ)
    (gs : ℕ → ℕ → ℝ) (ge : ℕ → ℝ) : ℝ :=
  memberTrancheOne r z i t a b g0 +
  memberTrancheTwo r z i t c g1 +
  replacementPayment h r g z i j t s gs estate ge
end ActuarialUnderpinsF


