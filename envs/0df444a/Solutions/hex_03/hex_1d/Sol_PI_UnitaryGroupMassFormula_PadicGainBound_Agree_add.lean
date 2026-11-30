-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.PadicGainBound.Agree.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:47:06.799599+00:00
-- url     : https://prove2.me/submissions/7dd0492b-482d-4df1-9831-e74a5a0fc846

import Definitions.hex_b1.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_AddPreservesExpCongruence
import Definitions.hex_08.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_PowMod
import Definitions.hex_f3.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_OneOfConstantCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PadicGainBound
variable {σ A : Type} [CommRing A]
namespace PI.UnitaryGroupMassFormula.PadicGainBound
namespace Agree
theorem _root_.solution {D : ℕ} {F F' G G' : MvPowerSeries σ A} (hF : Agree D F F') (hG : Agree D G G') :
    Agree D (F + G) (F' + G') := fun n hn => by rw [map_add, map_add, hF n hn, hG n hn]
end Agree
end PI.UnitaryGroupMassFormula.PadicGainBound
