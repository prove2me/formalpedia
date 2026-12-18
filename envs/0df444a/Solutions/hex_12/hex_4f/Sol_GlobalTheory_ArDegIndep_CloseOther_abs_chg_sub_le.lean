-- Prove2me | solution 1 for GlobalTheory.ArDegIndep.CloseOther.abs_chg_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:56:07.9205+00:00
-- url     : https://prove2.me/submissions/05e30a83-f983-493d-a663-6ae6d23e0777

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
import Definitions.hex_8c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionConvergesLocally
import Theorems.hex_d4.hex_15.Thm_GlobalTheory_ArDegIndep_CloseOther_hodge_gram_eq
import Theorems.hex_65.hex_e5.Thm_GlobalTheory_ArDegIndep_CloseOther_abs_log_grSq_sub_le
import Theorems.hex_e2.hex_5f.Thm_GlobalTheory_ArDegIndep_CloseOther_chg_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_AdaptedPeriods_exists_adapted
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_db.hex_cb.Thm_GlobalTheory_IsSymplecticBasis_exists_adapted
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_PointOfFrames_exists_adapted
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ZH_GradedCharts_exists_adapted
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.GradedNorm
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ArDegIndep GlobalTheory.ArDegIndep.CloseOther
variable {D : D7} {O : Setup D} {x : ToroidalCompactificationData O.s} {P : PolOf x O.Φ}
namespace GlobalTheory.ArDegIndep.CloseOther
theorem _root_.solution (hW : O.CoreWith x P) (x' : ToroidalCompactificationData O.s) (c : O.s.Comp) {R : ℝ} (hR : 2 ≤ R)
    (u : D.what₂.Tau → Fin O.N → ℝ) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ)
    (hz : ¬ LiesIn ((O.Φ.C c).down z) (genBd O.s.T.Z))
    (hr : x'.r (embOf O.κ.e σ) ((O.Φ.C c).down z) ≤ Real.sqrt R) :
    |chgWith O (metsOf x' O.Φ) c (some R) u σ z - O.chg c none u σ z| ≤ bnd O * ‖u‖ / R := by
  have hR0 : 0 < R := by linarith
  rw [chg_sub hW]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [bnd, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hu : |u y.1 y.2| ≤ ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (u y.1) y.2).trans (norm_le_pi_norm u y.1)
  have hS : |∑ w : Letter O.S.Dw, (O.ex y w : ℝ) * (Real.log (grSq ((x'.eigMetAt (embOf O.κ.e σ) (some R)).gram _
          ((O.Φ.C c).exists_adapted z).choose.2 w.1) w.2) -
        Real.log (grSq ((x.eigMetAt (embOf O.κ.e σ) none).gram _ ((O.Φ.C c).exists_adapted z).choose.2 w.1) w.2))| ≤
      2 / R * ∑ w : Letter O.S.Dw, |(O.ex y w : ℝ)| * (2 * (O.S.Dw.mult w.1 : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [abs_mul]
    have h1 := abs_log_grSq_sub_le x' hR _ _ hz hr ((O.Φ.C c).exists_adapted z).choose.2 w
    rw [hodge_gram_eq x' x hz] at h1
    have h2 : |Real.log (grSq ((x'.eigMetAt (embOf O.κ.e σ) (some R)).gram _
          ((O.Φ.C c).exists_adapted z).choose.2 w.1) w.2) -
        Real.log (grSq ((x.eigMetAt (embOf O.κ.e σ) none).gram _ ((O.Φ.C c).exists_adapted z).choose.2 w.1) w.2)| ≤
        2 * (O.S.Dw.mult w.1 : ℝ) * (2 / R) := h1
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (O.ex y w : ℝ))
    linarith
  rw [abs_div, abs_mul, abs_two]
  have := mul_le_mul hu hS (abs_nonneg _) (norm_nonneg _)
  have e : ‖u‖ * (2 / R * ∑ w : Letter O.S.Dw, |(O.ex y w : ℝ)| * (2 * (O.S.Dw.mult w.1 : ℝ))) / 2 =
      (∑ w : Letter O.S.Dw, |(O.ex y w : ℝ)| * (2 * (O.S.Dw.mult w.1 : ℝ))) * ‖u‖ / R := by
    field_simp
  rw [← e]
  exact div_le_div_of_nonneg_right this zero_le_two
end GlobalTheory.ArDegIndep.CloseOther
