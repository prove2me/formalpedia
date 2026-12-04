-- Prove2me | Definitions.hex_93.hex_db.Def_Development_WeilBound_ThetaLifts_SmallCones_WittOf
-- name    : Development_WeilBound_ThetaLifts_SmallCones_WittOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:39:35.328616+00:00
-- url     : https://prove2.me/theorems/93dbd093-95c9-5b46-81e0-66ab01437c31
-- title:
--   Witt Of
-- statement:
--   Definitions and structural lemmas for Witt Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/WittOf.lean

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_72.hex_7d.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKCT
open scoped TensorProduct Matrix NNReal
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr
end PositivityTheory.ThKCT
end


