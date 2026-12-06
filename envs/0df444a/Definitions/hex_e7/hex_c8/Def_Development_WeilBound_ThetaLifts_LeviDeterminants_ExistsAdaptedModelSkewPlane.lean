-- Prove2me | Definitions.hex_e7.hex_c8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelSkewPlane
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelSkewPlane
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:14:21.069484+00:00
-- url     : https://prove2.me/theorems/e7c8db34-b903-5d30-a081-3c2c778bee3d
-- title:
--   Exists Adapted Model Skew Plane
-- statement:
--   Definitions and structural lemmas for Exists Adapted Model Skew Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsAdaptedModelSkewPlane.lean

import Definitions.hex_da.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsRelationAdaptedVector
import Definitions.hex_c2.hex_8a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsModel0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKF0
end PositivityTheory.ThKF0


