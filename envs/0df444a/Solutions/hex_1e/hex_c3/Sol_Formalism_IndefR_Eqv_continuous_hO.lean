-- Prove2me | solution 1 for Formalism.IndefR.Eqv.continuous_hO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:30:36.161304+00:00
-- url     : https://prove2.me/submissions/f1104b05-9d71-4541-b097-08e97076cc3f

import Definitions.hex_3a.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHSmulRight
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
import Theorems.hex_79.hex_f2.Thm_Formalism_IndefR_Eqv_continuous_cA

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
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Eqv
theorem _root_.solution : Continuous fun p : WO S T × WO S T => hO S T p.1 p.2 := by
  have hc := continuous_cA (D := D)
  unfold hO
  fun_prop
end Formalism.IndefR.Eqv
