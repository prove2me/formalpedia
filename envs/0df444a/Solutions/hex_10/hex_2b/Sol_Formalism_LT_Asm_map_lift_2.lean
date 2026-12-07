-- Prove2me | solution 2 for Formalism.LT.Asm.map_lift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:49:07.780567+00:00
-- url     : https://prove2.me/submissions/ab14d327-a9f9-4872-9977-db6840b50ee0

import Definitions.hex_53.hex_1c.Def_Formalism_TorsionNormIteration_InvIntegralOfClass
import Definitions.hex_84.hex_13.Def_Formalism_FormalGroupLog_LogDeterminesLaw
import Definitions.hex_03.hex_92.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MapSubtypeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.LT Formalism.LT.Asm
open Formalism.G
open Formalism.G.LogP
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
theorem solution {τ : Type*} (F : MvPowerSeries τ K) (hF : IntegralMv F) :
    MvPowerSeries.map (unitBall K).subtype (lift F hF) = F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
