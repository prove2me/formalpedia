-- Prove2me | solution 2 for actuarial_e_service_all_components
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:28:44.819434+00:00
-- url     : https://prove2.me/submissions/ffccd5b1-469d-428b-9e18-52de4d0c7e2c

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_b0.hex_0a.Def_actuarial_d_mass
import Definitions.hex_bd.hex_63.Def_actuarial_d_valid
import Definitions.hex_92.hex_47.Def_actuarial_d_expect
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_50.hex_de.Def_actuarial_e_salaryMultiple
import Definitions.hex_d7.hex_52.Def_actuarial_e_serviceBundle

open ActuarialDeathE
theorem solution (k : ℝ) (salary accrued contributions : ℕ → ℝ) (t : ℕ) : serviceBundle k salary accrued contributions true true true t = salaryMultiple k salary t + accrued t + contributions t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
