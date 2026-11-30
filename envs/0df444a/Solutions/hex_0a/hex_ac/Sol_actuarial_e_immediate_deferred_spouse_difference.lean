-- Prove2me | solution 1 for actuarial_e_immediate_deferred_spouse_difference
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T20:31:43.924992+00:00
-- url     : https://prove2.me/submissions/129e9ef6-7fa2-4259-b562-50acf6211917

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_c0.hex_3d.Def_actuarial_e_spouseDue
import Definitions.hex_a7.hex_fd.Def_actuarial_e_spouseDueImmediate

open ActuarialDeathE



theorem solution (i j t : ℕ) : spouseDueImmediate i j t = spouseDue i j t + (if i < j ∧ t = i + 1 then (1 : ℝ) else 0) := by
  unfold spouseDueImmediate spouseDue ActuarialJointD.onlyY ActuarialJointD.dead ActuarialJointD.alive
  split_ifs <;> first | omega | norm_num | (exfalso; omega)

