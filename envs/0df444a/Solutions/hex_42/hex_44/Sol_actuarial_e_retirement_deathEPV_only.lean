-- Prove2me | solution 1 for actuarial_e_retirement_deathEPV_only
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T13:08:46.3194+00:00
-- url     : https://prove2.me/submissions/447af8d6-bc8a-45e5-9f5e-58bcfc9bca4f

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_32.hex_40.Def_actuarial_e_expect
import Definitions.hex_79.hex_a9.Def_actuarial_e_retired
import Definitions.hex_91.hex_bd.Def_actuarial_e_deathEPV

open ActuarialDeathE

theorem solution (h e r : ℕ) (p : ℕ → ℕ → ℝ) (disc retiredBenefit : ℕ → ℝ) : deathEPV h e r p disc (fun t => 0) (fun t => 0) retiredBenefit = expect h p (fun i j => disc (i + 1) * retired h r i * retiredBenefit (i + 1)) := by
  simp only [ActuarialDeathE.active, ActuarialDeathE.deathEPV, ActuarialDeathE.deathPV, ActuarialDeathE.deferred, ActuarialDeathE.expect, ActuarialDeathE.regimeLump, ActuarialDeathE.retired, ActuarialJointD.alive, ActuarialJointD.dead, ActuarialJointD.expect, ActuarialJointD.mass, ActuarialJointD.onlyY, ActuarialJointD.valid, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
