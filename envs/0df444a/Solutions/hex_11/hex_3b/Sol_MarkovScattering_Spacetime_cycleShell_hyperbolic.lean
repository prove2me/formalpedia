-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleShell_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:06:22.450475+00:00
-- url     : https://prove2.me/submissions/5dbe4470-c5b4-49d4-b516-78cfee041691

import Theorems.hex_06.hex_58.Thm_MarkovScattering_Spacetime_cycleShell_eq
import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime



theorem solution (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (x : ZMod n) :
    cycleShell n η x = (2 * Real.cosh η, 2 * Real.sinh η) := by
  rw [cycleShell_eq n hn, Real.cosh_eq, Real.sinh_eq]
  congr 1 <;> ring
