-- Prove2me | Definitions.hex_d1.hex_fe.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairRestrictionStatement
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairRestrictionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:54:09.52796+00:00
-- url     : https://prove2.me/theorems/d1fe8df6-77b8-5ff8-bea0-24d6e552930b
-- title:
--   Adapted Plane Pair Restriction Statement
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/AdaptedPlanePairRestrictionStatement.lean

import Definitions.hex_05.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairRestriction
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


