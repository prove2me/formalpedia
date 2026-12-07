-- Prove2me | Definitions.hex_6f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:48.896258+00:00
-- url     : https://prove2.me/theorems/6faba792-82ad-5371-b12c-81945c594e34
-- title:
--   Local Part Operator Compatible Statement
-- statement:
--   Definitions and structural lemmas for Local Part Operator Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartOperatorCompatibleStatement.lean

import Mathlib
import Definitions.hex_4c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorCompatible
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


