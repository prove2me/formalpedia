-- Prove2me | Definitions.hex_0a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIffStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:57:37.292223+00:00
-- url     : https://prove2.me/theorems/0af65189-623c-53f9-89c7-3241280eb27f
-- title:
--   Mem Unipotent Radical Iff Statement
-- statement:
--   Definitions and structural lemmas for Mem Unipotent Radical Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemUnipotentRadicalIffStatement.lean

import Mathlib
import Definitions.hex_1f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemUnipotentRadicalIff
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


