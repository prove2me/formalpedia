-- Prove2me | Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsAdaptedPlanesPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelsAdaptedPlanesPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:39:14.666035+00:00
-- url     : https://prove2.me/theorems/9aabd49b-b885-535b-8f9c-a90042c72e08
-- title:
--   Good Models Adapted Planes Pair
-- statement:
--   Definitions and structural lemmas for Good Models Adapted Planes Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodModelsAdaptedPlanesPair.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelAlt
import Definitions.hex_43.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


