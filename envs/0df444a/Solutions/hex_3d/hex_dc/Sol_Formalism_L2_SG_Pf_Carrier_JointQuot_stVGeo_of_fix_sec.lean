-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.stVGeo_of_fix_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:00:45.962592+00:00
-- url     : https://prove2.me/submissions/1378fd7a-b735-47e6-9983-59ad7ebbf9c3

import Mathlib
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
import Definitions.hex_63.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
import Theorems.hex_3e.hex_48.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVKer_of_fix
import Theorems.hex_4b.hex_a4.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_stVGeo_of_ker_sec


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
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (hFx : StVFix X u u')
    (hS : StVSec X u u') : StVGeo X u u' :=
  stVGeo_of_ker_sec X u u' (stVKer_of_fix X u u' hFx) hS
end Formalism.L2.SG.Pf.Carrier.JointQuot
