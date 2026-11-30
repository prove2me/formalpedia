-- Prove2me | solution 1 for actuarial_e_active_death_mass_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T18:44:45.177352+00:00
-- url     : https://prove2.me/submissions/6ddbbffb-016d-4229-80f9-01f123185f8c

import Mathlib
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_fb.hex_ab.Def_actuarial_e_validLaw
import Definitions.hex_5c.hex_8b.Def_actuarial_e_activeDeathMass

open ActuarialDeathE

theorem solution (h e : ℕ) (p : ℕ → ℕ → ℝ) (hp : validLaw h p) : 0 ≤ activeDeathMass h e p := by
  unfold activeDeathMass expect ActuarialJointD.expect
  obtain ⟨hp0, _⟩ := hp
  apply Finset.sum_nonneg; intro i hi
  apply Finset.sum_nonneg; intro j hj
  apply mul_nonneg (hp0 i hi j hj)
  unfold active; dsimp only; split_ifs <;> norm_num
