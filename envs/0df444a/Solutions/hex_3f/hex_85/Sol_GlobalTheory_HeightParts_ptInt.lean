-- Prove2me | solution 1 for GlobalTheory.HeightParts.ptInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:34:49.988037+00:00
-- url     : https://prove2.me/submissions/03f7086a-1914-47d7-a02d-8f221cbc6ff8

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_2b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorPointSemiFibrationStatement
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeDegreeHeightBoundedStatement
import Definitions.hex_53.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationLatticeDegreeHeightBoundedStatement
import Definitions.hex_23.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointIntegralityStatement
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_f2.hex_26.Thm_GlobalTheory_T_filtration_lattice_degree_height_bounded
import Theorems.hex_a1.hex_b0.Thm_GlobalTheory_T_interior_point_semi_fibration
import Theorems.hex_e1.hex_fc.Thm_GlobalTheory_T_lie_lattice_degree_height_bounded
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_T_semi_fibration_lie_lattice_full
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead
namespace GlobalTheory.HeightParts
theorem _root_.solution : Hypotheses2 → HypothesesH → PtInt := by
  intro hP hH D O hc hN A T H hr
  obtain ⟨C₂, hC₂⟩ := GlobalTheory.T.lie_lattice_degree_height_bounded hP hH D O hc hN A T H hr
  obtain ⟨C₃, hC₃⟩ := GlobalTheory.T.filtration_lattice_degree_height_bounded hP hH D O hc hN A T H hr
  refine ⟨max C₂ C₃, fun y hy => ?_⟩
  obtain ⟨K, _, _, F, ι, hg, ht⟩ := GlobalTheory.T.interior_point_semi_fibration hP hH D O hc hN A T H hr y hy
  obtain ⟨h, hh⟩ := (GlobalTheory.T.semi_fibration_lie_lattice_full K F).2.1
  refine ⟨K, inferInstance, inferInstance, F, h, hg, hh, (hC₂ y hy K F ι h ht hh).trans (le_max_left _ _), fun τ k hk => ?_⟩
  obtain ⟨e₁, e₂⟩ := hC₃ y hy K F ι h ht hh τ k hk
  exact ⟨stepLat O F τ k, inf_le_left, e₁, e₂.trans (le_max_right _ _)⟩
end GlobalTheory.HeightParts
