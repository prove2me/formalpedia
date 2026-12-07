-- Prove2me | Definitions.hex_56.hex_c7.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairLocalFactor
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairLocalFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:48.516113+00:00
-- url     : https://prove2.me/theorems/56c7fdae-19f7-5899-afc0-ec74bfe35134
-- title:
--   Adapted Plane Pair Local Factor
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Local Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/AdaptedPlanePairLocalFactor.lean

import Definitions.hex_a3.hex_d9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ThetaTowerHermitianSecondHolds
import Mathlib
import Definitions.hex_2d.hex_e5.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_Imports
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


