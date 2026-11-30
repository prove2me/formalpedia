-- Prove2me | Definitions.hex_22.hex_11.Def_actuarial_jlAtLeastOneAlive
-- name    : actuarial_jlAtLeastOneAlive
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T18:59:40.226998+00:00
-- url     : https://prove2.me/theorems/22110156-b348-4e8a-8191-b2953c7d7b6e
-- title:
--   Independent joint-life outcomes and probabilities: jlAtLeastOneAlive
-- statement:
--   Last-survivor year-end survival probability from disjoint outcomes. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   p_{xy}=p_xp_y,\quad p_{x\dagger y}=(1-p_x)p_y
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 132. Dickson, Hardy and Waters (2020), Actuarial Mathematics for Life Contingent Risks, multiple life insurance and reserves, https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/; S. D. Promislow (2015), Fundamentals of Actuarial Mathematics, multiple-life theory. Parent topic: Independent joint-life outcome probabilities, distinct survivors' reserves, outcome-specific death strain and mortality profit reconciliation with guaranteed reversionary benefits. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.cambridge.org/core/books/actuarial-mathematics-for-life-contingent-risks/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Definitions.hex_08.hex_97.Def_actuarial_jlBothAlive
import Definitions.hex_9a.hex_67.Def_actuarial_jlOnlyXAlive
import Definitions.hex_8e.hex_49.Def_actuarial_jlOnlyYAlive

namespace ActuarialValuation

noncomputable def jlAtLeastOneAlive (px py : ℝ) : ℝ := jlBothAlive px py+jlOnlyXAlive px py+jlOnlyYAlive px py

end ActuarialValuation


