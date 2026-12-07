-- Prove2me | Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:12:47.236459+00:00
-- url     : https://prove2.me/theorems/b7797bf5-7f6c-5a12-af6d-6b2deeee20c3
-- title:
--   Line Stabilizer Closed Statement
-- statement:
--   Definitions and structural lemmas for Line Stabilizer Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineStabilizerClosedStatement.lean

import Mathlib
import Definitions.hex_7e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerClosed
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


