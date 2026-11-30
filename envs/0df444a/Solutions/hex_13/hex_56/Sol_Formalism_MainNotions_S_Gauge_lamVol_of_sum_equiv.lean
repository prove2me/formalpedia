-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.lamVol_of_sum_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:48.244137+00:00
-- url     : https://prove2.me/submissions/2b7b8ea2-0bc3-418a-8f39-9608a04b9ce9

import Definitions.hex_9f.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfV
import Definitions.hex_1b.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MpUncurry
import Definitions.hex_3e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfVF
import Theorems.hex_b5.hex_7e.Thm_Formalism_MainNotions_S_Gauge_CdV_lamVol_of
import Theorems.hex_70.hex_0a.Thm_Formalism_MainNotions_S_Gauge_mp_cF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution {n P Q : ℕ} (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n) : LamVol ε e :=
  CdV.lamVol_of ε e (mp_cF ((Fin P ⊕ Fin Q) × (Fin P ⊕ Fin Q)))
end Formalism.MainNotions.S.Gauge
