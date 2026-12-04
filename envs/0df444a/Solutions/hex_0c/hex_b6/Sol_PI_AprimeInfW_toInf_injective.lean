-- Prove2me | solution 1 for PI.AprimeInfW.toInf_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:10.47297+00:00
-- url     : https://prove2.me/submissions/8a02e8f4-115e-49e3-8406-4620d4796039

import Mathlib
import Definitions.hex_2d.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpParts
import Definitions.hex_d2.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqOneOfToHAFin
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Theorems.hex_c8.hex_42.Thm_PI_AprimeInfU_eq_of_ofHA
import Theorems.hex_c9.hex_bb.Thm_PI_AprimeInfU_ofHAFin_congr
import Theorems.hex_2b.hex_b1.Thm_PI_AprimeInfU_ofHAInf_congr
import Theorems.hex_1f.hex_46.Thm_PI_AprimeInfU_toHA_fin_one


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
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix NNReal
namespace PI.AprimeInfW
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) :
    Function.Injective (X.toInf hb) := by
  intro s t h
  have e := PI.AprimeInfU.eq_of_ofHA X hb ((s, 1) : X.B.I.GA) ((t, 1) : X.B.I.GA)
    (PI.AprimeInfU.ofHAInf_congr X _ _ h)
    (PI.AprimeInfU.ofHAFin_congr X _ _ (by rw [PI.AprimeInfU.toHA_fin_one X hb s, PI.AprimeInfU.toHA_fin_one X hb t]))
  exact congrArg Prod.fst e
end PI.AprimeInfW
