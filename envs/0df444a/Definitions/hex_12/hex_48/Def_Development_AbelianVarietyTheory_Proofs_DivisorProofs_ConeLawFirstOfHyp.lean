-- Prove2me | Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfHyp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawFirstOfHyp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:18:09.154282+00:00
-- url     : https://prove2.me/theorems/124812b0-8fc3-5f09-8810-6fbef117aecd
-- title:
--   Cone Law First Of Hyp
-- statement:
--   Definitions and structural lemmas for Cone Law First Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeLawFirstOfHyp.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_f5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenPartitionStatement
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_18.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlaceStatement
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviShiftTransposeRelationStatement
import Definitions.hex_f0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlaceStatement
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentityStatement
import Definitions.hex_f8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.LemF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.LemF


