-- Prove2me | Definitions.hex_3e.hex_d6.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwoOf
-- name    : Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwoOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:47:31.842159+00:00
-- url     : https://prove2.me/theorems/3ed60fba-e0ac-5363-86d4-de392e7c4be6
-- title:
--   Tower Codimension Two Of
-- statement:
--   Definitions and structural lemmas for Tower Codimension Two Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TowerCodimensionTwoOf.lean

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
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


