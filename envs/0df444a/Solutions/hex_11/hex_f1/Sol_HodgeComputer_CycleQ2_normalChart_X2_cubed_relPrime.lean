-- Prove2me | solution 1 for HodgeComputer.CycleQ2.normalChart_X2_cubed_relPrime
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T10:56:21.28537+00:00
-- url     : https://prove2.me/submissions/0f96352c-e86e-480f-aa96-8016d5da10a2

import Definitions.hex_ae.hex_65.Def_HodgeComputerCycleQ2
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_06.hex_fd.Def_HodgeComputerCycleQ2SparseSource
import Definitions.hex_52.hex_04.Def_HodgeComputerCycleQ2ChartDivergence
import Definitions.hex_84.hex_5c.Def_HodgeComputerCycleQ2GradedLinear
import Definitions.hex_b2.hex_73.Def_HodgeComputerCycleQ2Character
import Definitions.hex_b1.hex_49.Def_HodgeComputerCycleQ2NumeratorCharacter
import Theorems.hex_43.hex_f5.Thm_HodgeComputer_CycleQ2_normalChart_X2_cubed_denominator_legal


set_option autoImplicit false
open HodgeComputer HodgeComputer.CycleQ2

theorem _root_.solution :
    IsRelPrime F ((MvPolynomial.X (R := ℂ) (2 : Fin 6) : AmbientPoly n) ^ (3 : ℕ)) := by
  exact HodgeComputer.CycleQ2.normalChart_X2_cubed_denominator_legal.2.2.2.1

