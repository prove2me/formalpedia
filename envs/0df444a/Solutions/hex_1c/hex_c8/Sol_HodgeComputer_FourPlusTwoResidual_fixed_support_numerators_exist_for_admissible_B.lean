-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.fixed_support_numerators_exist_for_admissible_B
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:52:10.444075+00:00
-- url     : https://prove2.me/submissions/aa36e1bc-5106-4005-a0f3-8b2f27b49222
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_89.hex_8b.Thm_HodgeComputer_FourPlusTwoResidual_exists_denominator_free_fixed_support_numerators
import Theorems.hex_f8.hex_70.Thm_HodgeComputer_FourPlusTwoResidual_fixedSupport_of_denominator_free_system

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial
open scoped BigOperators

theorem solution
    (B : MvPolynomial (Fin 3) ℂ) (_hB0 : B ≠ 0)
    (_hcop : ¬(affineCore ∣ B)) :
    ∃ (n : ℕ) (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      FixedSupportEquation B n N := by
  obtain ⟨N, hN⟩ := exists_denominator_free_fixed_support_numerators
  exact ⟨0, N, fixedSupport_of_denominator_free_system B N hN⟩
