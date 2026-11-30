-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.fixed_support_linear_system_solvable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T09:28:15.813949+00:00
-- url     : https://prove2.me/submissions/ef80ecee-f15f-41ea-aebc-b465ee3ad003
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_eb.hex_d8.Thm_HodgeComputer_FourPlusTwoResidual_exists_swept_support_denominator_of_degree
import Theorems.hex_66.hex_ff.Thm_HodgeComputer_FourPlusTwoResidual_fixed_support_numerators_exist_for_swept_B

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual

/-- WORMHOLE (math.AG/AC): high-degree swept support → linear numerators. -/
theorem solution :
    ∃ (B : MvPolynomial (Fin 3) ℂ) (n : ℕ) (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(affineCore ∣ B) ∧
          FixedSupportEquation B n N :=
  fixed_support_numerators_exist_for_swept_B exists_swept_support_denominator_of_degree
