-- Prove2me | Definitions.hex_42.hex_6d.Def_actuarial_clPriorUltimate
-- name    : actuarial_clPriorUltimate
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T07:23:32.452753+00:00
-- url     : https://prove2.me/theorems/426d329c-3467-4d83-808f-3ad231b12c64
-- title:
--   Prior expected ultimate and Bornhuetter-Ferguson reconciliation: clPriorUltimate
-- statement:
--   A priori ultimate claims are premium exposure multiplied by a selected expected loss ratio. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   E=P\ell
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 283. Klaus D. Schmidt, Methods and Models of Loss Reserving Based on Run-Off Triangles, Casualty Actuarial Society Forum (2006), https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf; Casualty Actuarial Society, The Bornhuetter-Ferguson Principle (2008), https://www.casact.org/sites/default/files/2021-07/Bornhuetter-Ferguson-Schmidt-Zocher.pdf. Parent topic: Finite cumulative claim triangles, volume-weighted age-to-age factors, development-to-ultimate and Bornhuetter-Ferguson reserve valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def clPriorUltimate (premium lossRatio : ℝ) : ℝ := premium * lossRatio

end ActuarialValuation


