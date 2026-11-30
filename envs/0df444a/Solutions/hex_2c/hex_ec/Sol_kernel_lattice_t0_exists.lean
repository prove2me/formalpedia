-- Prove2me | solution 1 for kernel_lattice_t0_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:43:28.399144+00:00
-- url     : https://prove2.me/submissions/b12efc64-8453-42fb-bfce-96c127b8cc49

import Mathlib
import Definitions.hex_01.hex_67.Def_Formalism_PeriodIntegrals_KerLat
import Definitions.hex_ae.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerCoordinatesZero_IntCoordsZero
import Definitions.hex_d6.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KernelLatticeT0Exists
import Theorems.hex_eb.hex_f0.Thm_PI_TwoDivisibility_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.KerLat.ExistsTwoTorsionOffKernels :=
  PI.TwoDivisibility.main
