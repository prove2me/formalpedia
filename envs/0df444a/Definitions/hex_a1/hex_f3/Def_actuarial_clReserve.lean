-- Prove2me | Definitions.hex_a1.hex_f3.Def_actuarial_clReserve
-- name    : actuarial_clReserve
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T07:16:51.131075+00:00
-- url     : https://prove2.me/theorems/a1f3560c-0e39-4d8f-a0fe-2645e86e085a
-- title:
--   Development to ultimate and outstanding reserve: clReserve
-- statement:
--   Outstanding claims reserve is the difference between estimated ultimate payments and payments already made. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   R_{CL}=C(F-1)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 283. Klaus D. Schmidt, Methods and Models of Loss Reserving Based on Run-Off Triangles, Casualty Actuarial Society Forum (2006), https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf; Casualty Actuarial Society, The Bornhuetter-Ferguson Principle (2008), https://www.casact.org/sites/default/files/2021-07/Bornhuetter-Ferguson-Schmidt-Zocher.pdf. Parent topic: Finite cumulative claim triangles, volume-weighted age-to-age factors, development-to-ultimate and Bornhuetter-Ferguson reserve valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/forum_06fforum_273.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_f2.hex_72.Def_actuarial_clUltimate

namespace ActuarialValuation

noncomputable def clReserve (latest factor : ℝ) : ℝ := clUltimate latest factor - latest

end ActuarialValuation


