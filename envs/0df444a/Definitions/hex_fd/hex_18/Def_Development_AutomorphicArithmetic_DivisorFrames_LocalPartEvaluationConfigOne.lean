-- Prove2me | Definitions.hex_fd.hex_18.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigOne
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:18.130638+00:00
-- url     : https://prove2.me/theorems/fd18755b-b99f-5f6b-b20f-0b85ee185815
-- title:
--   Local Part Evaluation Config One
-- statement:
--   Definitions and structural lemmas for Local Part Evaluation Config One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalPartEvaluationConfigOne.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_a2.hex_2a.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentSchwartzLocallyConstant
import Definitions.hex_57.hex_fb.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaPartitionTriple
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_a7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstant
import Definitions.hex_97.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZero
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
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


