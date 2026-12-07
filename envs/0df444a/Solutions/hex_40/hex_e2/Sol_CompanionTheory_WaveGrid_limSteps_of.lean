-- Prove2me | solution 1 for CompanionTheory.WaveGrid.limSteps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:04:27.884184+00:00
-- url     : https://prove2.me/submissions/c8193ca7-438d-4c95-b3d4-99697a4a6e2f

import Definitions.hex_17.hex_20.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_LimBdFpm
import Definitions.hex_77.hex_b2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_KDecayOfGap
import Definitions.hex_51.hex_23.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimStepsOf
import Theorems.hex_ae.hex_cf.Thm_CompanionTheory_CapEig_capelli_coefficient_continuity
import Theorems.hex_cc.hex_86.Thm_CompanionTheory_CapEig_capelli_coefficient_smooth
import Theorems.hex_bc.hex_7e.Thm_CompanionTheory_CapEig_coefEig_of_infChar
import Theorems.hex_b7.hex_86.Thm_CompanionTheory_LimBd_Main_beta_at_infinity_zero
import Theorems.hex_da.hex_da.Thm_CompanionTheory_LimBd_Main_generating_function_polynomial
import Theorems.hex_ce.hex_6b.Thm_CompanionTheory_LimBd_Main_phase_zero_alt
import Theorems.hex_1c.hex_f6.Thm_CompanionTheory_LimBd_Main_span_powers
import Theorems.hex_f9.hex_02.Thm_PI_UnitaryCorollaryDerivatives_generating_function_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq CompanionTheory.LimBd.Main
namespace CompanionTheory.WaveGrid
theorem _root_.solution (hI : PI.DSInfCharCap.DSInfCharCap) : LimSteps :=
  ⟨generating_function_polynomial, span_powers, CompanionTheory.CapEig.capelli_coefficient_smooth, CompanionTheory.CapEig.capelli_coefficient_continuity,
    CompanionTheory.CapEig.coefEig_of_infChar hI, phase_zero_alt, beta_at_infinity_zero⟩
end CompanionTheory.WaveGrid
