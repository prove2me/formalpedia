-- Prove2me | Definitions.hex_dc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegralStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T03:16:43.451858+00:00
-- url     : https://prove2.me/theorems/dcfc1034-768d-5074-a37c-f19fde2d04a8
-- title:
--   Continuous Function Stabilizer Integral Statement
-- statement:
--   Definitions and structural lemmas for Continuous Function Stabilizer Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousFunctionStabilizerIntegralStatement.lean

import Mathlib
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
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


