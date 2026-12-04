-- Prove2me | Definitions.hex_35.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ExistsUnitaryScalingIsotropic
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ExistsUnitaryScalingIsotropic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:15:44.733977+00:00
-- url     : https://prove2.me/theorems/35eb8a68-8a56-5d07-b22f-fd934fc78bc2
-- title:
--   Exists Unitary Scaling Isotropic
-- statement:
--   Definitions and structural lemmas for Exists Unitary Scaling Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/ExistsUnitaryScalingIsotropic.lean

import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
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
open PositivityTheory.Mix


