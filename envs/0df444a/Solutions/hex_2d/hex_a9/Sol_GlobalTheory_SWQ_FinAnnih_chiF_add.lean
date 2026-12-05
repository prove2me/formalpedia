-- Prove2me | solution 1 for GlobalTheory.SWQ.FinAnnih.chiF_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T23:43:45.91761+00:00
-- url     : https://prove2.me/submissions/e0f40337-2d47-4ad6-85cf-daf3fe7a7c00

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_43.hex_d5.Thm_GlobalTheory_SWQ_FinAnnih_pairA_add
import Theorems.hex_f4.hex_10.Thm_GlobalTheory_AdeleCharTwist_pairA_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FinAnnih
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SWQ.FinAnnih
theorem _root_.solution (ψ : AddChar (AF F) ℂ) (x y : Af F) : chiF ψ (x + y) = chiF ψ x * chiF ψ y := by
  unfold chiF
  rw [pairA_add, AddChar.map_add_eq_mul]
end GlobalTheory.SWQ.FinAnnih
