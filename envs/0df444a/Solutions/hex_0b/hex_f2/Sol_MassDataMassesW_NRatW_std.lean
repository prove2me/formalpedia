-- Prove2me | solution 1 for MassDataMassesW.NRatW.std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:24:35.379492+00:00
-- url     : https://prove2.me/submissions/a993d8a4-12a6-4ce6-9ace-aa9787a7da8f

import Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_4f.hex_ec.Thm_MassDataLevelSSteps_FrameW_frameOf_isStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW MassDataMassesW.NRatW
variable {D : D7} (X : HidaSetting D)
namespace MassDataMassesW.NRatW
theorem _root_.solution (u : D.what₂.Word) : (frameOf X u).IsStd X.B.I.cm.sig X.B.I.J (((D.mem u).A.T : ℕ) : X.B.I.F) :=
  MassDataLevelSSteps.FrameW.frameOf_isStd X u
end MassDataMassesW.NRatW
