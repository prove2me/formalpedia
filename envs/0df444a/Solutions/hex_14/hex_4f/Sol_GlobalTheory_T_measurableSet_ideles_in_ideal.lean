-- Prove2me | solution 1 for GlobalTheory.T.measurableSet_ideles_in_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:23.171067+00:00
-- url     : https://prove2.me/submissions/c2a2a2b7-217a-4a5f-8b42-212695128aea

import Mathlib
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetIdelesInIdeal
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetIdelesInIdealStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_9e.hex_e3.Thm_GlobalTheory_LocIdealMeas_measurableSet_locId


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped nonZeroDivisors TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔞 : FractionalIdeal (𝓞 E)⁰ E), 𝔞 ≠ 0 →
    MeasurableSet {l : (AE F E)ˣ | ∀ v : Pl F, compFin F E v (l : AE F E) ∈ GlobalTheory.LocIdeal.locId v 𝔞} := by
  first | exact @GlobalTheory.LocIdealMeas.measurableSet_locId | exact GlobalTheory.LocIdealMeas.measurableSet_locId | (intros; apply GlobalTheory.LocIdealMeas.measurableSet_locId <;> assumption)
end _root_.GlobalTheory.T
