-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.closingFactor_eq_two_mul_coupling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:56:37.329417+00:00
-- url     : https://prove2.me/submissions/a059d3e9-b738-4b62-b156-7faf01e3ba51

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem solution (n : Nat) :
    closingFactor n = 2 * couplingResidue n := by
  unfold closingFactor altSign couplingResidue
  cases h : n % 2 with
  | zero => rfl
  | succ _ => rfl
