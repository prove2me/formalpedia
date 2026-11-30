-- Prove2me | solution 1 for MassDataIdxSteps.reduction_image_every_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:07:03.352223+00:00
-- url     : https://prove2.me/submissions/f65bb58c-0854-4583-9c02-bba70b9a932e

import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Definitions.hex_d5.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfBasis
import Definitions.hex_26.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageEveryPlace
import Theorems.hex_ed.hex_5e.Thm_MassDataIdxSteps_stAdaptBasisA_holds
import Theorems.hex_4d.hex_84.Thm_MassDataIdxSteps_reduction_image_of_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (p : TypX X) : LevelReductionImage X hb p :=
  reduction_image_of_basis X p hb (stAdaptBasisA_holds X p)
end MassDataIdxSteps
