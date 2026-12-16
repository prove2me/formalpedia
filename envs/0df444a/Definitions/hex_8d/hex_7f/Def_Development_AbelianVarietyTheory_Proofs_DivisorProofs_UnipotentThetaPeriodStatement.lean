-- Prove2me | Definitions.hex_8d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentThetaPeriodStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentThetaPeriodStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:01:16.147687+00:00
-- url     : https://prove2.me/theorems/8d7faa15-ce6f-57d1-8736-342491feef4a
-- title:
--   Unipotent Theta Period Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Theta Period Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentThetaPeriodStatement.lean

import Mathlib
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentThetaPeriod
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


