-- Prove2me | Definitions.hex_3d.hex_54.Def_actuarial_e_guaranteeCapitalPV
-- name    : actuarial_e_guaranteeCapitalPV
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-16T17:43:01.324009+00:00
-- url     : https://prove2.me/theorems/3d54942d-d389-4d08-8fd2-0d24327caba8
-- title:
--   Present value of the commuted estate guarantee
-- statement:
--   Present value of the commuted estate guarantee. The commuted capital is paid once at member-death settlement and discounted back to valuation time.
--
--   The contractual and mortality relation is:
--
--   $$
--   G_{\text{capital}}=v_{i+1}K_{i+1}
--   $$
--
--   The object is defined at its stated payment dates. Amounts are per instalment or in pounds as appropriate; probabilities are dimensionless and discounts are to valuation.
-- source:
--   Originally derived finite-grid pension contract statement, based on the actuarial context in Chapter 10, p. 388, of Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, 3rd ed, Chapters 8–11. https://doi.org/10.1017/9781108784184 Specific benefit switches and endpoint rules are explicit new scheme assumptions, not verbatim textbook results.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_cd.hex_69.Def_actuarial_e_guaranteeCapitalAtDeath

namespace ActuarialDeathE
noncomputable def guaranteeCapitalPV (n h r g i : ℕ) (disc : ℕ → ℝ) (forward : ℕ → ℕ → ℝ) (base : ℕ → ℝ) : ℝ := disc (i + 1) * guaranteeCapitalAtDeath n h r g i forward base
end ActuarialDeathE


