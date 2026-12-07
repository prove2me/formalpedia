-- Prove2me | Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:33:14.908473+00:00
-- url     : https://prove2.me/theorems/927500cb-3352-5a0f-b6c8-267a23b19f0f
-- title:
--   Local Weil Operator Continuous Statement
-- statement:
--   Definitions and structural lemmas for Local Weil Operator Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorContinuousStatement.lean

import Mathlib
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuous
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
open scoped Classical


