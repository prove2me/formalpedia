-- Prove2me | Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqualStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T00:17:28.530796+00:00
-- url     : https://prove2.me/theorems/15e8aa0a-500d-5c86-983e-c8cc7eb78dc2
-- title:
--   Config ALocal Part Equal Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Part Equal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartEqualStatement.lean

import Mathlib
import Definitions.hex_4c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartEqual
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)


