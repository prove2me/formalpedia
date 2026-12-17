-- Prove2me | solution 1 for GlobalTheory.HodgeLogBd.abs_lnRatio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:47:58.249901+00:00
-- url     : https://prove2.me/submissions/314db53e-43b4-4652-aa36-32897dfcb569

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Theorems.hex_89.hex_3f.Thm_GlobalTheory_HodgeLogBd_abs_log_grSq_sub_le
import Theorems.hex_36.hex_db.Thm_GlobalTheory_HodgeLogBd_lnRatio_met
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f4.hex_26.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_gram_posDef
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_LieMet_IsBlockMetric_gram_posDef
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_posDef
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_ShFam_exp_le_rFlag
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c5.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_gram_posDef
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.GradedNorm GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HodgeLogBd
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s) (Φ : s.Flag)
namespace GlobalTheory.HodgeLogBd
theorem _root_.solution {C : ℝ} (hC : x.IsMuExp C) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (n : Pad.Letter S.Dw → ℤ)
    (p : Pts (Φ.C k).Y σ) (hp : (Φ.C k).π (under p) ∉ genBd s.T.Z) :
    |lnRatio (metsOf x Φ k none σ n) (refMet x Φ k σ n) p| ≤
      (∑ z : Pad.Letter S.Dw, |(n z : ℝ)|) / 2 * (C * Real.log (rFlag x Φ k σ p)) := by
  obtain ⟨g, hg⟩ := lnRatio_met (Φ.C k) (x.hodge (embOf κ.e σ)) (x.eigMet (embOf κ.e σ)) n p
  have hb : ¬ LiesIn ((Φ.C k).down p) (genBd s.T.Z) := hp
  have hr : 0 < rFlag x Φ k σ p := (Real.exp_pos 1).trans_le exp_le_rFlag
  have key : ∀ z : Pad.Letter S.Dw, |Real.log (grSq ((x.hodge (embOf κ.e σ)).gram _ g z.1) z.2) -
      Real.log (grSq (OddPrimesWithRootsOfUnity.gram x ((Φ.C k).down p) g z.1) z.2)| ≤ C * Real.log (rFlag x Φ k σ p) := fun z => by
    have h1 := fun v => (hC.2 _ _ hb g z.1 v).1
    have h2 := fun v => (hC.2 _ _ hb g z.1 v).2
    exact abs_log_grSq_sub_le (M := (x.hodge (embOf κ.e σ)).gram ((Φ.C k).down p) g z.1)
      (M₀ := OddPrimesWithRootsOfUnity.gram x ((Φ.C k).down p) g z.1) (r := rFlag x Φ k σ p) (C := C)
      (EigMet.pos _ _ _ _) (OddPrimesWithRootsOfUnity.gram_posDef x g z.1) hr h1 h2 z.2
  rw [OddPrimesWithRootsOfUnity.eigMet_gram] at hg
  have e : lnRatio (metsOf x Φ k none σ n) (refMet x Φ k σ n) p =
      lnRatio (C := cxSt D.what₂.LL) ((Φ.C k).met (x.hodge (embOf κ.e σ)) n)
        ((Φ.C k).met (OddPrimesWithRootsOfUnity.eigMet x (embOf κ.e σ)) n) p := rfl
  rw [e, hg]
  have hs : |∑ z : Pad.Letter S.Dw, (n z : ℝ) * (Real.log (grSq ((x.hodge (embOf κ.e σ)).gram ((Φ.C k).down p) g z.1) z.2) -
      Real.log (grSq (OddPrimesWithRootsOfUnity.gram x ((Φ.C k).down p) g z.1) z.2))| ≤
      (∑ z : Pad.Letter S.Dw, |(n z : ℝ)|) * (C * Real.log (rFlag x Φ k σ p)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (key z) (abs_nonneg _)
  rw [abs_div, abs_two, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hs zero_le_two
end GlobalTheory.HodgeLogBd
