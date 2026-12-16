-- Prove2me | solution 1 for GlobalTheory.AdForm.LevChiTop.emb_mem_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:12:55.028342+00:00
-- url     : https://prove2.me/submissions/9cc37817-14c6-49d9-93fd-69ce6ed58bd5

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_98.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StpTopIdxEq
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElt
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_32.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChiPowOfLevG
import Theorems.hex_f4.hex_10.Thm_GlobalTheory_AdForm_LevChiTop_ext_mem
import Theorems.hex_f4.hex_85.Thm_GlobalTheory_AdForm_LevChiTop_extM_map
import Theorems.hex_14.hex_c5.Thm_GlobalTheory_AdForm_LevChiTop_isExt_iff
import Theorems.hex_72.hex_8d.Thm_GlobalTheory_AdForm_LevChiTop_deep_twist
import Theorems.hex_e0.hex_2b.Thm_GlobalTheory_AdForm_LevChiTop_mem_GfC_iff
import Theorems.hex_5e.hex_bc.Thm_GlobalTheory_AdForm_LevChiTop_finM_of_hasMat
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ea.hex_c8.Thm_Formalism_IndefR_LatticeTransfer_NormTraceLemmas_norm_chi
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_64.hex_eb.Thm_GlobalTheory_AdForm_TwDat_Is_chOf_top_eq
import Theorems.hex_b9.hex_f3.Thm_GlobalTheory_AdForm_TwDat_Is_norm_chi
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LevChiTop
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
namespace GlobalTheory.AdForm.LevChiTop
theorem _root_.solution : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (Ch₀ : ℕ → Type) (A : TwDat I l Z u a Ch₀), A.Is → ∀ emb : GA (I.rec7 l Z) (I.rec7 l Z).sp.X' →* GA (I.rec7 l Z) ((I.rec7 l Z).sp.X B.R.m), IsEmbTop (D := (I.rec7 l Z)) (TC.z0 X u) emb → ∀ (bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))) (K : ClassesAtPrimes (D := (I.rec7 l Z)) (u := u) (I.fm l u a) bad), I.ReadsP a K.lev.Lb K.lev.U K.lev.chi (fun c => (K.y c).1) K.lat (fun c s => (K.stabI c s).1) → (∃ n : ℕ, 0 < n ∧ ∀ κ, K.lev.chi κ ^ n = 1) → ∀ β h (κ : K.lev.U), GlobalTheory.Core.Rk.Top.HasMat h κ.1 → ∃ hU : emb h ∈ A.U B.R.m β, A.chi B.R.m β ⟨emb h, hU⟩ = K.lev.chi κ ∧ ‖((K.lev.chi κ : ℂˣ) : ℂ)‖ = 1 := by
  intro B X I hI hP l Z u a Ch₀ A hA emb hemb bad K hK hfin β h κ hh
  obtain ⟨-, gP, -, hsp⟩ := TC.spaces_in_coordinates I hI hP l Z
  have gN := (hsp B.R.m le_rfl).1
  have hU' : K.lev.U ≤ Formalism.L2.Col.UAd B.sp.cm (B.R.N B.R.m - 1) := fun x hx => by
    have h1 := ((K.lev.U_eq x).1 hx).1
    rw [gP] at h1
    exact h1
  obtain ⟨hm, hc⟩ := ext_mem I hI l u a (hA.reads B.R.m le_rfl)
    (fun b d g' hd => hA.top b d g' _ hd ((isExt_iff I hI hP l Z u _ _ _).2 rfl)) hK β
    (fun c => TwDat.Is.chOf_top_eq I hI hP l Z u a Ch₀ A hA c β) hU'
    (deep_twist I hI l Z a gN (A.K B.R.m le_rfl β).lev) (deep_twist I hI l Z a gP K.lev) (hA.fin B.R.m le_rfl β) hfin κ
  have he := (isExt_iff I hI hP l Z u _ _ _).1 (hemb h)
  have hG : emb h ∈ GfC _ := by
    refine (mem_GfC_iff _ (rankN (I.rec7 l Z) B.R.m le_rfl) _).2 ?_
    refine (congrArg (fun M => Matrix.map M (infPart (I.rec7 l Z))) he).trans ((extM_map _ _ _).trans ?_)
    exact (congrArg (TilX.extM _) ((mem_GfC_iff _ (rankP (I.rec7 l Z)) _).1 hh.1)).trans (TilX.extM_one _)
  have hF : (TilX.extGL (Formalism.L2.Col.N_m_succ B.R) κ.1).1 = finM _ (rankN (I.rec7 l Z) B.R.m le_rfl) (emb h) := by
    refine Eq.symm ((congrArg (fun M => Matrix.map M (toEAf (I.rec7 l Z))) he).trans ((extM_map _ _ _).trans ?_))
    exact congrArg (TilX.extM _) (finM_of_hasMat hh)
  have hU : emb h ∈ A.U B.R.m β := (hA.U B.R.m le_rfl β _).2 ⟨hG, ⟨_, hm⟩, hF⟩
  have e : A.chi B.R.m β ⟨emb h, hU⟩ = K.lev.chi κ := (hA.chi B.R.m le_rfl β ⟨emb h, hU⟩ ⟨_, hm⟩ hF).trans hc
  exact ⟨hU, e, e ▸ hA.norm_chi B.R.m le_rfl β _⟩
end GlobalTheory.AdForm.LevChiTop
