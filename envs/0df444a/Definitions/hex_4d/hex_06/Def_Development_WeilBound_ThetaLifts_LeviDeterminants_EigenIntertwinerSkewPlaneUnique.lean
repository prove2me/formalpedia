-- Prove2me | Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:53:07.332509+00:00
-- url     : https://prove2.me/theorems/4d066cc4-3e86-539a-af5c-636e551782a4
-- title:
--   Eigen Intertwiner Skew Plane Unique
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Skew Plane Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EigenIntertwinerSkewPlaneUnique.lean

import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_dc.hex_41.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoLeaves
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
end PositivityTheory.ThKF0


