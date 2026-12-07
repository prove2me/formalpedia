-- Prove2me | Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:43:50.46847+00:00
-- url     : https://prove2.me/theorems/d67102e2-a22b-5489-b11b-d45883cea2fb
-- title:
--   Constant Term Unipotent Integral Bound Statement
-- statement:
--   Definitions and structural lemmas for Constant Term Unipotent Integral Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermUnipotentIntegralBoundStatement.lean

import Mathlib
import Definitions.hex_c4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBound
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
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


