-- Prove2me | solution 2 for PI.AprimeInfW.stdConjEx_of_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:43:50.049506+00:00
-- url     : https://prove2.me/submissions/5c3f098c-dda6-4b21-8156-879f3937bf05

import Mathlib
import Definitions.hex_49.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FixIffSpan
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
import Theorems.hex_e1.hex_8a.Thm_PI_AprimeInfW_stabInfV_holds
import Theorems.hex_06.hex_22.Thm_PI_AprimeInfW_stdConjEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
  Formalism.L2.SG.Measures
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution (h : WittBlock) : StdConjEx := stdConjEx_of stabInfV_holds h
end PI.AprimeInfW
