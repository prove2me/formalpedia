-- Prove2me | Definitions.hex_05.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairRestriction
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:36.864158+00:00
-- url     : https://prove2.me/theorems/0523f1ba-268d-54e7-b544-83e3ba37c05f
-- title:
--   Adapted Plane Pair Restriction
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/AdaptedPlanePairRestriction.lean

import Mathlib
import Definitions.hex_2d.hex_e5.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_Imports
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_0b.hex_73.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExistsAdaptedBasisHermitian
import Definitions.hex_16.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_DarbouxCoordinatesGoodModel
import Definitions.hex_d4.hex_85.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedBasisHermitianUnique
import Definitions.hex_c0.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExistsRestrictionExtendByZero
import Definitions.hex_75.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExtendByZeroMemSchA
import Definitions.hex_d2.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExtendByZeroSchwartzBruhatMap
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
noncomputable section
namespace GlobalTheory.ThKMixXEx
end GlobalTheory.ThKMixXEx
namespace GlobalTheory.ThKMixXEx
end GlobalTheory.ThKMixXEx


