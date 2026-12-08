-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Carrier.JointQuot.extC_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:50:58.886794+00:00
-- url     : https://prove2.me/submissions/7c0ef5eb-c627-442f-a159-d27028f5330b

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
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
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (w : Point D.host.E (D.R.rS + 1)) (a b : Fin (D.R.rS + 1)) :
    Measurable fun c : FreeE w → ℂ => extC w c a b := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold FreeE; try unfold extC; first | fun_prop | continuity | measurability | simp_all | aesop)
