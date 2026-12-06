-- Prove2me | Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelPairOfTriplesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelPairOfTriplesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:52:27.580492+00:00
-- url     : https://prove2.me/theorems/a2f9a18b-08d5-533c-834b-ab2a66e14aa9
-- title:
--   Exists Model Pair Of Triples Statement
-- statement:
--   Definitions and structural lemmas for Exists Model Pair Of Triples Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModelPairOfTriplesStatement.lean

import Mathlib
import Definitions.hex_82.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelPairOfTriples
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


