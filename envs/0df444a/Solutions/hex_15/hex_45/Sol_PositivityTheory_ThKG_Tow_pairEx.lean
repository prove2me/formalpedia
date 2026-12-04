-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.pairEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:19:53.045757+00:00
-- url     : https://prove2.me/submissions/c2cb1e9d-4be7-4a46-b5b7-79a0f4aeaad9

import Definitions.hex_3e.hex_d6.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwoOf
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Definitions.hex_9e.hex_f9.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneSkew
import Definitions.hex_81.hex_4b.Def_Development_WeilBound_ThetaLifts_TowerModels_StabEx
import Definitions.hex_c8.hex_15.Def_Development_WeilBound_ThetaLifts_TowerModels_ModelEx
import Definitions.hex_af.hex_a1.Def_Development_WeilBound_ThetaLifts_TowerModels_WeilExOf
import Definitions.hex_ad.hex_d0.Def_Development_WeilBound_ThetaLifts_TowerModels_TowerCodimensionTwo
import Theorems.hex_3b.hex_6c.Thm_GlobalTheory_Mem_Th_weilEx_of
import Theorems.hex_ab.hex_da.Thm_PositivityTheory_ThKG_Tow_modelEx
import Theorems.hex_8c.hex_d0.Thm_PositivityTheory_ThKG_Tow_pairEx_of
import Theorems.hex_94.hex_9a.Thm_PositivityTheory_ThKG_Tow_weilEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKG.Tow
theorem _root_.solution (h : WeilPairExists) : PairEx := pairEx_of modelEx (weilEx_of h)
end PositivityTheory.ThKG.Tow
