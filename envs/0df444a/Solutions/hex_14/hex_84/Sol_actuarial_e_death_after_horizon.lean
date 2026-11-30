-- Prove2me | solution 1 for actuarial_e_death_after_horizon
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T12:13:17.988998+00:00
-- url     : https://prove2.me/submissions/ee6953af-5ac6-4e79-b68c-2f7234ad7678

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_ce.hex_ed.Def_actuarial_e_active
import Definitions.hex_1e.hex_97.Def_actuarial_e_deferred
import Definitions.hex_79.hex_a9.Def_actuarial_e_retired

open ActuarialDeathE

theorem solution (h e r : ℕ) : active h e h + deferred h e r h + retired h r h = 0 := by
  simp [ActuarialDeathE.active, ActuarialDeathE.deferred, ActuarialDeathE.retired, ActuarialJointD.alive, ActuarialJointD.dead, ActuarialJointD.expect, ActuarialJointD.mass, ActuarialJointD.onlyY, ActuarialJointD.valid]
