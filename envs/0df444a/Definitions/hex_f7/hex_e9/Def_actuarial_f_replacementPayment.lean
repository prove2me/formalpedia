-- Prove2me | Definitions.hex_f7.hex_e9.Def_actuarial_f_replacementPayment
-- name    : actuarial_f_replacementPayment
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-26T12:19:01.15613+00:00
-- url     : https://prove2.me/theorems/f7e907b1-1cb4-4a64-a140-7336ee1df14b
-- title:
--   Replacement payment
-- statement:
--   Replacement payment models a guarantee that temporarily replaces the otherwise payable spouse amount. The formula specifies the actual due-date basis and contractual beneficiary or indexation conditions.
--
--   The defining or asserted relationship is:
--
--   $$
--   C^{\text{rep}}_t=C^S_t\mathbf1_{\{e_i(t)=0\}}+C^E_t
--   $$
-- source:
--   Original derived finite-scenario pension contract mathematics. Independent context: Dickson, Hardy and Waters (2020), Chapters 10 and 11 (contingent pensions and valuation), https://doi.org/10.1017/9781108784184; Promislow (2015), §13.3.1 (DB pensions), §§4.4 and 15.3 (guaranteed and stochastic annuities), https://www.wiley.com/en-us/Fundamentals+of+Actuarial+Mathematics%2C+3rd+Edition-p-9781118782460. The benefit switches, thresholds, annual maxima and survivor endpoints are explicit illustrative contract terms, not claimed textbook quotations or universally prescribed UK rights. The cited Promislow §13.3.1, defined benefit pension plans begins at p. 204; this is contextual source attribution rather than a claim that the custom pension rule occurs verbatim on that page.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_cc.hex_ea.Def_actuarial_f_estateDue
import Definitions.hex_e7.hex_45.Def_actuarial_f_estateInstalment
import Definitions.hex_59.hex_30.Def_actuarial_f_spouseInstalment

namespace ActuarialUnderpinsF
noncomputable def replacementPayment (h r g z i j t : ℕ)
    (spouseBase : ℕ → ℕ → ℝ) (gs : ℕ → ℕ → ℝ)
    (estateBase ge : ℕ → ℝ) : ℝ :=
  (if estateDue h r g i t = 1 then 0 else spouseInstalment h z i j t spouseBase gs) +
    estateInstalment h r g z i t estateBase ge
end ActuarialUnderpinsF


