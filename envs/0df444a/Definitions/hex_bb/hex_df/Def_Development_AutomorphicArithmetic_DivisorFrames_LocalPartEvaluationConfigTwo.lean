-- Prove2me | Definitions.hex_bb.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigTwo
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigTwo
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T11:54:51.925296+00:00
-- url     : https://prove2.me/theorems/bbdf8121-6d48-51e8-95fc-f2c35a22f503
-- title:
--   Local Part Evaluation Config Two
-- statement:
--   Definitions and structural lemmas for Local Part Evaluation Config Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalPartEvaluationConfigTwo.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_2b.hex_d0.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaPartitionTripleAlt
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitaryStabilizerLiftsToSmallerSpace
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Definitions.hex_6f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatibleStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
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
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


