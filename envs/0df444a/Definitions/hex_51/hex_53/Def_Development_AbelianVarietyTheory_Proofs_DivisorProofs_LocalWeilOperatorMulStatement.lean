-- Prove2me | Definitions.hex_51.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:35.089058+00:00
-- url     : https://prove2.me/theorems/5153d2c9-3566-5208-9f2b-1b4bf39dfda6
-- title:
--   Local Weil Operator Mul Statement
-- statement:
--   Definitions and structural lemmas for Local Weil Operator Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorMulStatement.lean

import Mathlib
import Definitions.hex_2c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMul
import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)


