-- Prove2me | Definitions.hex_b6.hex_f6.Def_actuarial_whLinearCurve
-- name    : actuarial_whLinearCurve
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-10T10:13:40.825385+00:00
-- url     : https://prove2.me/theorems/b6f67360-70eb-4ecb-a174-33fad05e3de0
-- title:
--   Composite graduation objective and invariance: whLinearCurve
-- statement:
--   An exactly affine mortality sequence has constant first differences and zero second differences. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   g_i=a+bi
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 156. Casualty Actuarial Society (1968), Proceedings of the Casualty Actuarial Society Volume LV, Graduation section, https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf; Nels M. Valerius, Notes on Whittaker-Henderson Formula A, Proceedings of the Casualty Actuarial Society LIV (1967), p. 218, https://www.casact.org/sites/default/files/database/proceed_proceed67_67218.pdf. Parent topic: Actuarial graduation of crude mortality estimates, exposure-weighted data fidelity, first and second order finite difference roughness penalties. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/sites/default/files/database/proceed_proceed68_1968.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ActuarialValuation

noncomputable def whLinearCurve (intercept slope : ℝ) (i : ℕ) : ℝ := intercept + slope * (i : ℝ)

end ActuarialValuation


