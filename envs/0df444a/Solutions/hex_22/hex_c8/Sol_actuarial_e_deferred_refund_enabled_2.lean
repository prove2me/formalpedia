-- Prove2me | solution 2 for actuarial_e_deferred_refund_enabled
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:19.203246+00:00
-- url     : https://prove2.me/submissions/4ac68674-a1e4-488b-b784-26d5878a88ef

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_8e.hex_e9.Def_actuarial_e_revaluedDeferred
import Definitions.hex_06.hex_43.Def_actuarial_e_deferredBundle

open ActuarialDeathE
theorem solution (atExit : ℝ) (growth capitalFactor refund : ℕ → ℝ) (t : ℕ) : deferredBundle atExit growth capitalFactor refund true t = revaluedDeferred atExit growth t * capitalFactor t + refund t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
