-- Prove2me | Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T23:25:43.018419+00:00
-- url     : https://prove2.me/theorems/acdbfbca-9a55-537d-a48b-db027c86e939
-- title:
--   Exists Adapted Model Two Planes
-- statement:
--   Definitions and structural lemmas for Exists Adapted Model Two Planes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsAdaptedModelTwoPlanes.lean

import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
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
namespace PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
end PositivityTheory.ThKF0


