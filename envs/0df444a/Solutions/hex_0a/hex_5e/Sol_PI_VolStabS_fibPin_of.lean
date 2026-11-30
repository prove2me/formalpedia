-- Prove2me | solution 1 for PI.VolStabS.fibPin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:54:18.385167+00:00
-- url     : https://prove2.me/submissions/e976ff92-06e9-4d17-a700-5b7db6a9cca0

import Mathlib
import Definitions.hex_8f.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProd
import Definitions.hex_05.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SWeqOm
import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibUniq
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_08.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocExOf
import Theorems.hex_50.hex_3b.Thm_PI_VolStabS_fibPin_holds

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
theorem _root_.solution (_h1 : DensFibInf) (_h2 : DensFibV) (_hL : LatSB) : FibPin := fibPin_holds
end PI.VolStabS
