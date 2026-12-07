-- Prove2me | solution 1 for GlobalTheory.ChainTw.RModel.rChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:52.775535+00:00
-- url     : https://prove2.me/submissions/da905f32-2149-43ac-b88b-e3b860a992fa

import Mathlib
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepExactNS
import Definitions.hex_3e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TowerAtPre
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_84.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharTameAtOfFactorsThroughResidue
import Definitions.hex_0e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnderEqOfConj
import Theorems.hex_e8.hex_ac.Thm_GlobalTheory_ChainTw_RModel_stages
import Theorems.hex_fb.hex_4e.Thm_GlobalTheory_ChainTw_RModel_steps
import Theorems.hex_c2.hex_95.Thm_GlobalTheory_ChainTw_RModel_twist_of
import Theorems.hex_46.hex_02.Thm_GlobalTheory_ChainTw_RModel_com_is
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_ChainTw_RModel_xiR_ne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qb1_steps
import Theorems.hex_e1.hex_47.Thm_Formalism_HN_twist_of
import Theorems.hex_21.hex_33.Thm_GlobalTheory_ChainOnto_RelInh_com_is


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainTw GlobalTheory.ChainTw.RModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.ChainTw.RModel
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) (hM : R.IsModels) (hC : R.IsChain) (h : RangeX R) : RChain R h := fun t =>
  ⟨twist_of R hL t (com_is R hL hM hC t) (xiR_ne R hL t), (stages R hL hM t).1, (stages R hL hM t).2, (steps R hC h t).1, (steps R hC h t).2⟩
end GlobalTheory.ChainTw.RModel
