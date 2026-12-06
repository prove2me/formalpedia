-- Prove2me | Definitions.hex_c3.hex_c1.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_HermitianAdaptedPairOfPair
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_HermitianAdaptedPairOfPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:08:36.89831+00:00
-- url     : https://prove2.me/theorems/c3c1bef2-ee2c-5437-a723-42a5d1625f42
-- title:
--   Hermitian Adapted Pair Of Pair
-- statement:
--   Definitions and structural lemmas for Hermitian Adapted Pair Of Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/HermitianAdaptedPairOfPair.lean

import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPairOfPair
import Mathlib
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


