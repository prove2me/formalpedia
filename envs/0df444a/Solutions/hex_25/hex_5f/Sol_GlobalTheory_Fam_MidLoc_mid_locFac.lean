-- Prove2me | solution 1 for GlobalTheory.Fam.MidLoc.mid_locFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:58:41.979064+00:00
-- url     : https://prove2.me/submissions/51978622-aa20-4216-9eed-d515d7e8d92a

import Mathlib
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocXiEqMulMidXi
import Definitions.hex_e2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotLevGEmpty
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowChoiceValueStatement
import Definitions.hex_6f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryFiniteIndex
import Theorems.hex_05.hex_2d.Thm_GlobalTheory_Fam_MidLoc_nonempty_colCh
import Theorems.hex_d9.hex_6e.Thm_GlobalTheory_Fam_MidLoc_nonempty_rowCh
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_80.hex_ca.Thm_Formalism_MainNotions_LatticeVariant_chain
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_aa.hex_bb.Thm_GlobalTheory_Core_Rk_Pts_EvAll_some
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_f9.hex_7c.Thm_GlobalTheory_Fam_MidLoc_locXi_eq_mul_midXi
import Theorems.hex_13.hex_f3.Thm_GlobalTheory_Fam_MidLoc_midXi_isLocFac
import Theorems.hex_3a.hex_6a.Thm_GlobalTheory_Fam_TopLocFac_nonempty_colCh
import Theorems.hex_69.hex_88.Thm_GlobalTheory_Fam_TopLocFac_nonempty_rowCh
import Theorems.hex_8c.hex_4a.Thm_GlobalTheory_HolDict_Chart_chain
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_SS_Dil_chain
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_T_valuation_uniformizer_sub_qOf_lt_of_gRead
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.MidLoc
namespace GlobalTheory.Fam.MidLoc
theorem _root_.solution : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → ∀ (u : B.Word) (a : GeoAll W u), a.Is → a.True → ∀ (n : Fin a.n) (j : ℕ) (hj : j + 1 ≤ B.R.m), j + 2 < B.R.m → ∃ c : ℂ, c ≠ 0 ∧ ∀ t (J : QJ a t), J.Reads → ∀ (α : J.Ch j) (γ : J.Ch (j + 1)), ∃ Ξ : Matrix (Fin ((I.rec7 l Z).sp.X (j + 1)).rank) (Fin ((I.rec7 l Z).sp.X j).rank) (I.rec7 l Z).host.E → ℂ, GlobalTheory.LocMod.IsLocFac (I.rec7 l Z) (pk W).ψ _ _ (a.pl n).1 ((a.G n).cg j) Ξ ∧ ∀ (P : GlobalTheory.QTw.BadPr I (W.P.I.tup t)), P.1 = (a.pl n).1 → ∀ z, B.embLL (GlobalTheory.QTw.locXi J.A j (J.ι j α) (J.ι (j + 1) γ) P (GlobalTheory.QTw.homOf I l Z j hj z)) = c * Ξ z := by
  intro B X I l Z L hT Gi Gl Kc Yd cX ex W hW u a ha hat n j hj hj2
  have hs : (a.G n).s + 1 + 1 = B.R.m := (a.G n).hs
  obtain ⟨c, H⟩ : ∃ c, j + 1 + c = (a.G n).s := ⟨(a.G n).s - (j + 1), by omega⟩
  have hR := (ha.tie (fun t => (nonempty_rowCh (lvP W) hW.pk.bot.hyp.2.2.2.1.chain u a.g t).some)
    fun t => (nonempty_colCh (D := I.rec7 l Z) u _).some).2
  obtain ⟨C, hC0, hC⟩ := locXi_eq_mul_midXi hW ha hR n (GlobalTheory.T.valuation_uniformizer_sub_qOf_lt_of_gRead W hW u a _ _ hR n) j c H hj
  exact ⟨C, hC0, fun t J hJ α γ => ⟨midXi a n j c H, midXi_isLocFac ha hat hR n j c H, hC t J hJ α γ⟩⟩
end GlobalTheory.Fam.MidLoc
