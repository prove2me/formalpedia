-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ext.fub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:05:50.943514+00:00
-- url     : https://prove2.me/submissions/abe579fa-d091-4786-90fd-f9fe1ceef1f9

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_7f.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_Leaves
import Definitions.hex_d0.hex_77.Def_Development_WeilBound_ThetaLifts_SmallCones_GenSmallOf
import Definitions.hex_f6.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_Kernel
import Definitions.hex_37.hex_4d.Def_Development_WeilBound_ThetaLifts_SmallCones_MixABOf
import Definitions.hex_08.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_TwoExp
import Definitions.hex_0a.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_SliceSummable
import Definitions.hex_66.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_NormLeSum
import Definitions.hex_ef.hex_6f.Def_Development_WeilBound_ThetaLifts_SmallCones_LineInt
import Definitions.hex_8d.hex_fc.Def_Development_WeilBound_ThetaLifts_SmallCones_SchInt
import Definitions.hex_7a.hex_b1.Def_Development_WeilBound_ThetaLifts_SmallCones_TateAbs
import Definitions.hex_b1.hex_3f.Def_Development_WeilBound_ThetaLifts_SmallCones_IntegrableProdOfBound
import Definitions.hex_ec.hex_51.Def_Development_WeilBound_ThetaLifts_SmallCones_Unfold
import Definitions.hex_26.hex_6a.Def_Development_WeilBound_ThetaLifts_SmallCones_UnipEx
import Definitions.hex_20.hex_ac.Def_Development_WeilBound_ThetaLifts_SmallCones_StabDec
import Definitions.hex_93.hex_db.Def_Development_WeilBound_ThetaLifts_SmallCones_WittOf
import Definitions.hex_0e.hex_7c.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitLatMap
import Definitions.hex_06.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaExOf
import Definitions.hex_1c.hex_e0.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinDataOf
import Definitions.hex_0f.hex_a6.Def_Development_WeilBound_ThetaLifts_SmallCones_SoStab
import Definitions.hex_8a.hex_ee.Def_Development_WeilBound_ThetaLifts_SmallCones_FormSwapZero
import Definitions.hex_f5.hex_cd.Def_Development_WeilBound_ThetaLifts_SmallCones_LinExOf
import Definitions.hex_65.hex_15.Def_Development_WeilBound_ThetaLifts_SmallCones_SoZero
import Definitions.hex_1e.hex_c0.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaExp
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_fe.hex_c5.Thm_PositivityTheory_ThKCT_ctFub_of
import Theorems.hex_00.hex_22.Thm_PositivityTheory_ThKCT_unipEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKCT
namespace Ext
theorem _root_.solution (h : Ext) : CTFub := ctFub_of unipEx_of h.basic h.top h.eps
end Ext
end PositivityTheory.ThKCT
