-- Prove2me | Definitions.hex_9e.hex_f9.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneSkew
-- name    : Development_WeilBound_ThetaLifts_TowerModels_PlaneSkew
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:22:12.187451+00:00
-- url     : https://prove2.me/theorems/9ef9c5ec-fe8f-5659-98ab-d30cd3e8b30a
-- title:
--   Plane Skew
-- statement:
--   Definitions and structural lemmas for Plane Skew, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneSkew.lean

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_1f.hex_1e.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
end PositivityTheory.ThKG.Tow
end


