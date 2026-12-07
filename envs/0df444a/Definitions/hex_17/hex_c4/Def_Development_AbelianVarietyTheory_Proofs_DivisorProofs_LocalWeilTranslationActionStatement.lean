-- Prove2me | Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationActionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:52.139359+00:00
-- url     : https://prove2.me/theorems/17c4ff7f-f54e-564b-be19-a4a1355ff9f9
-- title:
--   Local Weil Translation Action Statement
-- statement:
--   Definitions and structural lemmas for Local Weil Translation Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilTranslationActionStatement.lean

import Mathlib
import Definitions.hex_36.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilTranslationAction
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


