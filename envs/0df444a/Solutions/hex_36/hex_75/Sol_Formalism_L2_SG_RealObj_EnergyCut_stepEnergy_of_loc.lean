-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyCut.stepEnergy_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:06:02.930473+00:00
-- url     : https://prove2.me/submissions/894f209b-e7be-46b7-be80-90f51b2551cc

import Mathlib
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Theorems.hex_61.hex_47.Thm_Formalism_L2_SG_RealObj_EnergyCut_intOOe_le_of_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.EnergyCut
theorem _root_.solution (h : StepLocEnergy) : Formalism.L2.SG.RealObj.InfCut.StepEnergy := by
  intro D X u u' sc hsc hP hC
  obtain ⟨hd, hL⟩ := h D X u u' sc hsc hP hC
  exact intOOe_le_of_loc X u u' sc hd hL
end Formalism.L2.SG.RealObj.EnergyCut
