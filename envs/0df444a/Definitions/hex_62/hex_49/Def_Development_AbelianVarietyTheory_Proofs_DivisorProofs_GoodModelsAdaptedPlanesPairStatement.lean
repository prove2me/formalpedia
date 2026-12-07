-- Prove2me | Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsAdaptedPlanesPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsAdaptedPlanesPairStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:23.026833+00:00
-- url     : https://prove2.me/theorems/6249d1f7-f0ce-5c7e-aa41-7c79252c0508
-- title:
--   Good Models Adapted Planes Pair Statement
-- statement:
--   Definitions and structural lemmas for Good Models Adapted Planes Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodModelsAdaptedPlanesPairStatement.lean

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsAdaptedPlanesPair
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelAlt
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


