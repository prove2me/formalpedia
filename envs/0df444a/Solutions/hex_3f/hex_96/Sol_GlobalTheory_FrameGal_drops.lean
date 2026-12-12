-- Prove2me | solution 1 for GlobalTheory.FrameGal.drops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:04.433479+00:00
-- url     : https://prove2.me/submissions/c69c2f76-2aaa-45de-b8f3-243205d587f1

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_41.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationOfHyp
import Definitions.hex_50.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeGtTwoBounds
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphyStatement
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_e4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStatementOfSmall
import Theorems.hex_5e.hex_c7.Thm_Formalism_BasicNotions_D7_n_pos
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_6f.hex_9a.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Dom_anti
import Theorems.hex_48.hex_5f.Thm_Formalism_L2_DIV_RecNums_L_ge
import Theorems.hex_81.hex_f1.Thm_Formalism_L2_SG_Pf_n_pos
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_c0.hex_53.Thm_Formalism_MainNotions_J_n_pos
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_b9.Thm_Formalism_MainNotions_Lnk_m_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_52.hex_57.Thm_GlobalTheory_GLm_Cell_Ov_bt
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_2f.hex_53.Thm_GlobalTheory_LiftsToDetOne_block
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGal
open Formalism.BasicNotions Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds GlobalTheory.GalDef
namespace GlobalTheory.FrameGal
theorem _root_.solution {T : Type} {P : Par} {W : Wts T} (hP : P.Hyp) (hL : P.Large) (hW : W.Ok P) (τ : T) :
    (1 ≤ kc P + W.j τ → W.lam τ (kc P + W.j τ) < W.lam τ (kc P + W.j τ - 1)) ∧
    (kc P + W.j τ + P.t < P.Nr → W.lam τ (kc P + W.j τ + P.t) < W.lam τ (kc P + W.j τ)) := by
  have hrows := hW.what₂ τ
  have ht := hP.t_ge
  have hm := hP.m_pos
  have hk := hP.m_le
  have htr : (6 : ℝ) ≤ P.t := by exact_mod_cast (by omega : 6 ≤ P.t)
  have hkr : (1 : ℝ) ≤ P.k := by exact_mod_cast (by omega : 1 ≤ P.k)
  have hl : 0 ≤ 2 * P.b / P.lstar := by
    have := hL.L_ge
    have := hP.S_nonneg
    have hL0 : 0 ≤ P.L := by linarith
    unfold Par.lstar Par.N Par.b
    positivity
  have hb : W.bot P τ = (W.lam τ (kc P + W.j τ) : ℤ) + P.Nr - (kc P + W.j τ + P.t : ℕ) := by
    unfold Wts.bot Wts.U Formalism.CohomologicalDescent.UnitNormBounds.UN
    rw [hW.block τ _ (by omega) (by omega)]
    omega
  have hc := hW.centre τ
  have he : (P.t : ℝ) < W.e τ := by
    have hw : 2 * (P.t : ℝ) < P.w'' := by have := hL.w_gt; linarith
    have hb' := hP.b'_pos
    have hx := hP.x_ge
    have hn : (1 : ℝ) ≤ P.n := by exact_mod_cast hP.n_pos
    have hw' : P.w'' ≤ P.b' := div_le_self hb'.le (one_le_mul_of_one_le_of_one_le hx hn)
    by_cases h2 : τ ∈ W.T2
    · have h3 := (hW.thick τ h2).1.1
      have h4 := hL.b_gt
      have h5 : (1 : ℝ) ≤ (P.k : ℝ) ^ 2 := one_le_pow₀ hkr
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (P.t : ℝ))]
    · rcases hW.other τ h2 with ⟨⟨bt, h3, -, h4, -⟩, -⟩ | ⟨⟨h3, -⟩, -⟩
      · have : 0 ≤ P.b' / P.x := by positivity
        linarith
      · linarith
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · refine lt_of_le_of_ne (hW.anti τ _ _ (by omega) (by omega)) fun e => ?_
    have hU : W.U P τ (kc P + W.j τ - 1) = W.bot P τ + P.t := by
      rw [hb]
      unfold Wts.U Formalism.CohomologicalDescent.UnitNormBounds.UN
      rw [← e]
      omega
    by_cases hj : W.j τ = 0
    · have h2 := (hW.cloud τ (kc P + W.j τ - 1) (by omega)).1
      have h3 := (hW.window τ).1
      rw [hU] at h2
      have h4 : (W.xm τ : ℝ) ≤ (W.bot P τ : ℝ) + P.t := by exact_mod_cast h2
      linarith
    · have h2 := (hW.low τ (kc P + W.j τ - 1) (by omega) (Or.inl (by omega))).1
      rw [hU, show ((W.bot P τ + P.t : ℤ) : ℝ) - W.c τ + W.e τ = ((P.t : ℝ) + 1) / 2 by push_cast; linarith,
        abs_of_nonneg (by linarith)] at h2
      linarith
  · refine lt_of_le_of_ne (hW.anti τ _ _ (by omega) h1) fun e => ?_
    have hU : W.U P τ (kc P + W.j τ + P.t) = W.bot P τ - 1 := by
      rw [hb]
      unfold Wts.U Formalism.CohomologicalDescent.UnitNormBounds.UN
      rw [e]
      omega
    have h2 := (hW.low τ (kc P + W.j τ + P.t) h1 (Or.inr le_rfl)).1
    rw [hU, show ((W.bot P τ - 1 : ℤ) : ℝ) - W.c τ + W.e τ = -(((P.t : ℝ) + 1) / 2) by push_cast; linarith,
      abs_neg, abs_of_nonneg (by linarith)] at h2
    linarith
end GlobalTheory.FrameGal
