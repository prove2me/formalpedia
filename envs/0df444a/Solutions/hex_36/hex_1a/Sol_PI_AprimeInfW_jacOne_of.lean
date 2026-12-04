-- Prove2me | solution 1 for PI.AprimeInfW.jacOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:19:30.495987+00:00
-- url     : https://prove2.me/submissions/21e86737-f918-4692-81df-2755033735c2

import Mathlib
import Definitions.hex_d4.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarCut
import Definitions.hex_a2.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushSupp
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
import Theorems.hex_21.hex_47.Thm_PI_AprimeInfW_jacOneFor_of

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
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hK : KPos) (hR : LocRatio) : JacOne := by
  intro D X u' ψ hT μinf νinf fibInf hP Ω a hC J hJ1 hJc Ω₂ hΩ₂ hΩ₂n c₀ hid
  exact jacOneFor_of (Pr := TrivialChartCondition) hK
    (fun X u' ψ hT μinf νinf fibInf hP Ω a hC _ => hR X u' ψ hT μinf νinf fibInf hP Ω a hC)
    X u' ψ hT μinf νinf fibInf hP Ω a hC trivial J hJ1 hJc Ω₂ hΩ₂ hΩ₂n c₀ hid
end PI.AprimeInfW
