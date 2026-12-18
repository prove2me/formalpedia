-- Prove2me | Definitions.hex_f9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:54:26.561764+00:00
-- url     : https://prove2.me/theorems/f9085b65-d3dd-5bf2-bf68-265ce956d3fb
-- title:
--   Config ALocal Eigen Stabilizer
-- statement:
--   Definitions and structural lemmas for Config ALocal Eigen Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenStabilizer.lean

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_f8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizerStatement
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementLocalIdeleExistsStatement
import Definitions.hex_60.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartTripleStatement
import Definitions.hex_74.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeALocalPartStabilizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConeLeviInt
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
end GlobalTheory.ConeLeviInt
end


