-- Prove2me | solution 1 for PIW.MassDataColumns.hModel_of_adapt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:56.061342+00:00
-- url     : https://prove2.me/submissions/d8df89be-a205-491d-8074-7952e73a1791

import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
import Definitions.hex_21.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
import Definitions.hex_9d.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCountStepOfModels
import Definitions.hex_a9.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfFrameBasis
import Definitions.hex_b5.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfAdapted
import Definitions.hex_c6.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffSG
import Definitions.hex_5d.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdapt
import Theorems.hex_fe.hex_c4.Thm_PIW_MassDataColumns_hModel_of_adapt0
import Theorems.hex_8d.hex_78.Thm_PIW_MassDataColumns_adaptedFrame_of_adaptedQ
import Theorems.hex_c0.hex_e9.Thm_MassDataIdxSteps_latCoreX_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
    (h : HAdaptQ X hb u p) : HModel X u p :=
  hModel_of_adapt0 latCoreX_holds X u p (adaptedFrame_of_adaptedQ X hb u p h)
end PIW.MassDataColumns
