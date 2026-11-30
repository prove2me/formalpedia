-- Prove2me | solution 1 for actuarial_e_censored_death_lump
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T12:11:59.76684+00:00
-- url     : https://prove2.me/submissions/4ff1382c-578f-4476-b9e4-07f4cbf7e1c9

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_cf.hex_f8.Def_actuarial_e_regimeLump

open ActuarialDeathE

theorem solution (h e r : ℕ) (service defer retire : ℕ → ℝ) : regimeLump h e r h service defer retire = 0 := by
  simp [ActuarialDeathE.active, ActuarialDeathE.deferred, ActuarialDeathE.regimeLump, ActuarialDeathE.retired, ActuarialJointD.alive, ActuarialJointD.dead, ActuarialJointD.expect, ActuarialJointD.mass, ActuarialJointD.onlyY, ActuarialJointD.valid]
