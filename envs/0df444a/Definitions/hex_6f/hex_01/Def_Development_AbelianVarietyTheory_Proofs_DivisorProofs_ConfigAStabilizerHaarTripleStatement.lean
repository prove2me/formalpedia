-- Prove2me | Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarTripleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarTripleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T04:05:59.374482+00:00
-- url     : https://prove2.me/theorems/6f01d480-9d74-5f68-be10-0d68246fa355
-- title:
--   Config AStabilizer Haar Triple Statement
-- statement:
--   Definitions and structural lemmas for Config AStabilizer Haar Triple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarTripleStatement.lean

import Mathlib
import Definitions.hex_37.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarTriple
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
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


