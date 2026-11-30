-- Prove2me | Definitions.hex_c5.hex_b3.Def_actuarial_jlOutcomeReserve
-- name    : actuarial_jlOutcomeReserve
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T19:00:07.540196+00:00
-- url     : https://prove2.me/theorems/c5b38742-615d-464c-9f87-35f2ddec38cd
-- title:
--   Outcome-dependent reserves, benefits and death strain: jlOutcomeReserve
-- statement:
--   Correct future liability for each of four exhaustive alive/dead outcome states. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   D_{s}=B_s+V_s-(V_0+P)(1+i)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace ActuarialValuation

noncomputable def jlOutcomeReserve (vBoth vOnlyX vOnlyY vNone : ℝ) (state : Fin 4) : ℝ := if state=0 then vBoth else if state=1 then vOnlyX else if state=2 then vOnlyY else vNone

end ActuarialValuation


