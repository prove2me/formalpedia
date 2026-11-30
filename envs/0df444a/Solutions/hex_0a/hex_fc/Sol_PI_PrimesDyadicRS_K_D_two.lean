-- Prove2me | solution 1 for PI.PrimesDyadicRS.K.D_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:04:33.374011+00:00
-- url     : https://prove2.me/submissions/bb2c5412-5727-4019-8f75-33b7a414fca3

import Mathlib
import Definitions.hex_42.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_ThetaDiff
import Definitions.hex_a4.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_SmallLoop
import Definitions.hex_86.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run1
import Definitions.hex_55.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run2
import Definitions.hex_06.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run3
import Definitions.hex_bd.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run4
import Definitions.hex_ca.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_SmallNaturalNumbersBound
import Theorems.hex_85.hex_5d.Thm_PI_PrimesDyadicRS_K_pc_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PrimesDyadicRS PI.PrimesDyadicRS.K
open Real
namespace PI.PrimesDyadicRS.K
theorem _root_.solution : D 2 = 1 := by
  have h1 := pc_succ 1
  rw [Nat.primeCounting_one, if_pos Nat.prime_two] at h1
  simp only [D, show (2 : ℕ) / 2 = 1 by norm_num, Nat.primeCounting_one]
  omega
end PI.PrimesDyadicRS.K
