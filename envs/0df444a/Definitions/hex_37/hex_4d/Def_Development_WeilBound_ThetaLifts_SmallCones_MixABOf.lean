-- Prove2me | Definitions.hex_37.hex_4d.Def_Development_WeilBound_ThetaLifts_SmallCones_MixABOf
-- name    : Development_WeilBound_ThetaLifts_SmallCones_MixABOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:41.625654+00:00
-- url     : https://prove2.me/theorems/374dbf6e-9a1b-5752-b5a1-d06096e96fa6
-- title:
--   Mix ABOf
-- statement:
--   Definitions and structural lemmas for Mix ABOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/MixABOf.lean

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open Matrix (vecMulVec)
end PositivityTheory.ThKCT.Ker


