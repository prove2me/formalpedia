-- Prove2me | Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinned0OfGap
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinned0OfGap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:03:40.414575+00:00
-- url     : https://prove2.me/theorems/b8060dfe-0b01-5c8a-b9f8-3d0af8d73ba9
-- title:
--   Mi Pinned0 Of Gap
-- statement:
--   Definitions and structural lemmas for Mi Pinned0 Of Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/MiPinned0OfGap.lean

import Mathlib
import Definitions.hex_70.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FinXClosed
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_39.hex_29.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_AutomorphicFormsFiniteDimensional
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WuDecayOfGap
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Theorems.hex_59.hex_90.Thm_CompanionTheory_D_gk_RF_automorphic_forms_finite_dimensional
import Theorems.hex_23.hex_69.Thm_CompanionTheory_Lime_BM_wuDecayOfGap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_b2.hex_75.Thm_Formalism_L2_SG_Pf_finXC_of
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_7f.hex_b4.Thm_GlobalTheory_Core_Rk_TrueD_bare
import Theorems.hex_40.hex_88.Thm_GlobalTheory_wuDecayOfGap
import Theorems.hex_fc.hex_a0.Thm_PI_WeylForKWork_DimensionInduction_into
import Theorems.hex_20.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_left_inv
import Theorems.hex_7d.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_right_inv
import Theorems.hex_40.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_coefWeightedLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.SG.PackageTie2 Formalism.L2.SG.SpectralTiesReal Formalism.L2.SG.ConcreteSettingExists
namespace GlobalTheory.Core.Rk
theorem finX_of_gap : Formalism.L2.SG.PoincareAmplitudeLowerBounds.FinXC :=
  haveI : Fact Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc := ⟨ReciprocityTheory.ChartRestriction.DS.coefWeightedLoc⟩
  Formalism.L2.SG.Pf.finXC_of GlobalTheory.wuDecayOfGap CompanionTheory.D.gk.RF.automorphic_forms_finite_dimensional
def STrue0.ofGap {D : D7} {F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u} (S : STrue0 D F₀) (h : GapHyp D) : STrue D F₀ :=
  S.withFin (finX_of_gap D S.toSTies h)
def STrue.equivOfGap {D : D7} (F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u) (h : GapHyp D) : STrue D F₀ ≃ STrue0 D F₀ where
  toFun S := S.bare
  invFun S := S.ofGap h
  left_inv _ := rfl
  right_inv _ := rfl
def STrue0.ofSTiesR {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts}
    {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl K Yd cX} {R : Formalism.L2.RecT ex} (S : STiesR R)
    (pin : ∀ x : S.X.B.I.E, HEq (S.X.ιE x) x) : STrue0 D fun u => (R.T.cols.forms u).to0 where
  toSTies := S.toSTies
  tr := S.tr
  into := S.into
  bij := S.bij
  lev := S.lev
  colPin := S.colPin
  inst := S.inst
  locTied := S.locTied
  pin := pin
section Worlds
open GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)}
def World0.ofGap (w : World0 I l Z) (h : GapHyp (I.rec7 l Z)) : World I l Z := w.withFin (finX_of_gap _ w.S.toSTies h)
end Worlds
end GlobalTheory.Core.Rk
end


