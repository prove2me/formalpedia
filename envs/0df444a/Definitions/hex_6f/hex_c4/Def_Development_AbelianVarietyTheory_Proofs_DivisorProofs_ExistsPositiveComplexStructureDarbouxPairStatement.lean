-- Prove2me | Definitions.hex_6f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPairStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:14:13.175925+00:00
-- url     : https://prove2.me/theorems/6fc4ccc1-b297-5b19-bbc9-6fff5360f0e6
-- title:
--   Exists Positive Complex Structure Darboux Pair Statement
-- statement:
--   Definitions and structural lemmas for Exists Positive Complex Structure Darboux Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveComplexStructureDarbouxPairStatement.lean

import Mathlib
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPair
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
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
open scoped Classical


