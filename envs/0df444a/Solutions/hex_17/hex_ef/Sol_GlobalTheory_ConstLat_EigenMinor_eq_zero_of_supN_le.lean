-- Prove2me | solution 1 for GlobalTheory.ConstLat.EigenMinor.eq_zero_of_supN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:13.860203+00:00
-- url     : https://prove2.me/submissions/329741b0-b3b0-4424-84fe-09c083906ba6

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Definitions.hex_00.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalizationNearDistinctEigenvalues
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_c2.hex_fa.Thm_GlobalTheory_ConstLat_le_supN
import Theorems.hex_c7.hex_54.Thm_GlobalTheory_FlagZ_IsHh_eq_zero
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_0a.hex_0d.Thm_GlobalTheory_KS_Sym_Der_eq_zero
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_21.hex_b1.Thm_GlobalTheory_LogDR_IsNabla_eq_zero
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.EigenMinor
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)
namespace GlobalTheory.ConstLat.EigenMinor
theorem _root_.solution {n : ℕ} {x : Fin n → K} (h : supN w x ≤ 0) : x = 0 := by
  funext i
  have := (le_supN w x i).trans h
  exact w.eq_zero.1 (le_antisymm this (w.nonneg _))
end GlobalTheory.ConstLat.EigenMinor
