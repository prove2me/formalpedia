-- Prove2me | Definitions.hex_bb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:50:03.233437+00:00
-- url     : https://prove2.me/theorems/bb9fa648-0e6c-5121-9aac-d0c0289affc2
-- title:
--   Local Stabilizer Haar Right Invariant Statement
-- statement:
--   Definitions and structural lemmas for Local Stabilizer Haar Right Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalStabilizerHaarRightInvariantStatement.lean

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerHaarRightInvariant
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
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
open GlobalTheory.ThK.LemF.QuotInv


