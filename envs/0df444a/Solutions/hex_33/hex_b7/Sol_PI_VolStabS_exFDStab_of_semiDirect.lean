-- Prove2me | solution 1 for PI.VolStabS.exFDStab_of_semiDirect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:14.014132+00:00
-- url     : https://prove2.me/submissions/70a09e5a-b436-481d-80c8-a87450c1b4a1

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_17.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_FundamentalDomainExists
import Definitions.hex_64.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStab
import Theorems.hex_7b.hex_05.Thm_PI_VolStabS_exFDStab_of
import Theorems.hex_0c.hex_6a.Thm_PI_VolStabS_sCHA_of_lcscHA
import Theorems.hex_24.hex_c7.Thm_PI_VolStabS_discHF_of_discHA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution (h1 : PI.VolSemiDirect.W.LcscHA) (h2 : PI.VolSemiDirect.W.DiscHA) :
    ExFDStab :=
  exFDStab_of (sCHA_of_lcscHA h1) (discHF_of_discHA h2)
end PI.VolStabS
