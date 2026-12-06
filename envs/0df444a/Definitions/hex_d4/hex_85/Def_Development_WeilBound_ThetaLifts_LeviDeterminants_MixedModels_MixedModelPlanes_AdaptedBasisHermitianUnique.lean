-- Prove2me | Definitions.hex_d4.hex_85.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedBasisHermitianUnique
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedBasisHermitianUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:13:23.162888+00:00
-- url     : https://prove2.me/theorems/d4858c65-988c-58bd-995a-e92196337d82
-- title:
--   Adapted Basis Hermitian Unique
-- statement:
--   Definitions and structural lemmas for Adapted Basis Hermitian Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/AdaptedBasisHermitianUnique.lean

import Definitions.hex_56.hex_9a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptedIndexVectorCompatibility
import Mathlib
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


