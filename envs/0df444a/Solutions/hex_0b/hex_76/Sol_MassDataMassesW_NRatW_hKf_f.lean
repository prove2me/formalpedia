-- Prove2me | solution 1 for MassDataMassesW.NRatW.hKf_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:32.686944+00:00
-- url     : https://prove2.me/submissions/557f0cd1-f5b4-489e-b981-079ed04b4841

import Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Theorems.hex_a3.hex_1e.Thm_MassDataMassesW_NRatW_Kf_apply
import Theorems.hex_0b.hex_f2.Thm_MassDataMassesW_NRatW_std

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
theorem _root_.solution (u : D.what₂.Word) : ∀ a b, ∑ j, Kf X X.eR a j * X.fR b j = if a = b then 1 else 0 := by
  intro a b
  rw [Kf_apply]
  exact (std X u).2.2.1 a b
end MassDataMassesW.NRatW
