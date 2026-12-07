-- Prove2me | Definitions.hex_f8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:47:44.96946+00:00
-- url     : https://prove2.me/theorems/f8277205-a42b-5775-a764-6345b5ec4488
-- title:
--   Local Part Eval Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Local Part Eval Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartEvalStabilizerStatement.lean

import Mathlib
import Definitions.hex_24.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartEvalStabilizer
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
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


