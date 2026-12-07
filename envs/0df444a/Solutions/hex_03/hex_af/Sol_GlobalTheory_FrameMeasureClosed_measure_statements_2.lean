-- Prove2me | solution 2 for GlobalTheory.FrameMeasureClosed.measure_statements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:59:04.23143+00:00
-- url     : https://prove2.me/submissions/e433715c-4821-4966-9fff-0968e5020682

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_b1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetOfBlockTriangularInjective
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetMulStrictLowerEqOne
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableAtAdjugate
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ChangeDifferentiableOn
import Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLeOfSection
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralImageLeConst
import Definitions.hex_84.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetBorSat
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Theorems.hex_2d.hex_de.Thm_GlobalTheory_FrameMeasureClosed_kapGG_holds
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_FrameMeasureClosed_measInv_holds
import Theorems.hex_e8.hex_57.Thm_GlobalTheory_FrameMeasureClosed_frameMeas_holds
import Theorems.hex_02.hex_00.Thm_GlobalTheory_FrameMeasureClosed_extF_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameMeasureClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FrameMeasureClosed
theorem _root_.solution :
    (KapGGStatement (E := E)) ∧ (MeasInvStatement (E := E)) ∧ (FrameMeasStatement (E := E)) ∧
      (ExtFStatement (E := E)) :=
  ⟨kapGG_holds, measInv_holds, frameMeas_holds, extF_holds⟩
end GlobalTheory.FrameMeasureClosed
