-- Prove2me | solution 1 for Formalism.IndefR.Fin.symplO_snd_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:13:26.132068+00:00
-- url     : https://prove2.me/submissions/cdd1d089-d836-495a-9169-cd4f6f74f9e8

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_92.hex_56.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThC
import Definitions.hex_58.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_HeisSt
import Theorems.hex_d2.hex_a5.Thm_Formalism_IndefR_Fin_trace_snd_eq_zero
import Theorems.hex_f3.hex_3e.Thm_Formalism_IndefR_Fin_finPart_hO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct ComplexConjugate ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
set_option synthInstance.maxHeartbeats 200000
namespace Formalism.IndefR.Fin
theorem _root_.solution (u w : MO S T) (hu : u.map (finPart D) = 0) : sndA D.host.F (symplO S T u w) = 0 := by
  unfold symplO
  refine trace_snd_eq_zero _ ?_
  rw [map_mul (finPart D), finPart_hO S T u w hu, mul_zero]
end Formalism.IndefR.Fin
