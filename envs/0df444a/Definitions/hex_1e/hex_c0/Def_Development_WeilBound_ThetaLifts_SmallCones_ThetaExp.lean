-- Prove2me | Definitions.hex_1e.hex_c0.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaExp
-- name    : Development_WeilBound_ThetaLifts_SmallCones_ThetaExp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:28:56.647693+00:00
-- url     : https://prove2.me/theorems/1ec082a3-643b-5be5-acba-48323047d1ff
-- title:
--   Theta Exp
-- statement:
--   Definitions and structural lemmas for Theta Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ThetaExp.lean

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
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_58.hex_11.Thm_GlobalTheory_SymConst_semi
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_UnitarySwap_SelfDual_pair
import Theorems.hex_1e.hex_3b.Thm_PositivityTheory_Member_ZakTransform_Z_decay
import Theorems.hex_49.hex_56.Thm_PositivityTheory_ThKCT_Arch_decay
import Theorems.hex_97.hex_09.Thm_PositivityTheory_ThKCT_Fr_IsFr_stab
import Theorems.hex_40.hex_5f.Thm_PositivityTheory_ThKCT_LineOK_fin
import Theorems.hex_fb.hex_f6.Thm_PositivityTheory_ThKG_Tow_Levi_IsFr_stab
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair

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
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
structure Ext : Prop where
  mixW : MixW
  mixX : MixX
  basic : ThetaBasic
  evZero : EvZero
  evCone : EvCone
  stab : StabEx
  pair : PairEx
  plane : PlaneHerm
  top : GrpTop
  eps : EpsOf
  triple : TriplePair
  weil : WeilConv
  dom : DomWeil
  semi : SoSemi
  decay : SoDecay
  vol : FinVolU
  fin : SoFin
end PositivityTheory.ThKCT
end


