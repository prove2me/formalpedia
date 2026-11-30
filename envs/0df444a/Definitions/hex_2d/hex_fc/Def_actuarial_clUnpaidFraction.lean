-- Prove2me | Definitions.hex_2d.hex_fc.Def_actuarial_clUnpaidFraction
-- name    : actuarial_clUnpaidFraction
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T07:23:43.524125+00:00
-- url     : https://prove2.me/theorems/2dfc91d6-a31e-4841-9f26-65ce76be369f
-- title:
--   Prior expected ultimate and Bornhuetter-Ferguson reconciliation: clUnpaidFraction
-- statement:
--   Unpaid proportion equals one less the reciprocal age-to-ultimate factor. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   u=1-1/F
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 283. Klaus D. Schmidt, Methods and Models of Loss Reserving Based on Run-Off Triangles, Casualty Actuarial Society Forum (2006), https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf; Casualty Actuarial Society, The Bornhuetter-Ferguson Principle (2008), https://www.casact.org/sites/default/files/2021-07/Bornhuetter-Ferguson-Schmidt-Zocher.pdf. Parent topic: Finite cumulative claim triangles, volume-weighted age-to-age factors, development-to-ultimate and Bornhuetter-Ferguson reserve valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_52.hex_65.Def_actuarial_clPaidFraction

namespace ActuarialValuation

noncomputable def clUnpaidFraction (factor : ℝ) : ℝ := 1 - clPaidFraction factor

end ActuarialValuation


