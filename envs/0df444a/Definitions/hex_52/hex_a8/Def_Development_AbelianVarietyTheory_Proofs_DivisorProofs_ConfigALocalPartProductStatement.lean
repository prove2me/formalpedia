-- Prove2me | Definitions.hex_52.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:43.070124+00:00
-- url     : https://prove2.me/theorems/52a86a09-8912-50fe-91f1-b5f5e7950f12
-- title:
--   Config ALocal Part Product Statement
-- statement:
--   Definitions and structural lemmas for Config ALocal Part Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProductStatement.lean

import Mathlib
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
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


