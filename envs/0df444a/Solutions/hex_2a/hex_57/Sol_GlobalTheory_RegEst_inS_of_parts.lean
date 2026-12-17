-- Prove2me | solution 1 for GlobalTheory.RegEst.inS_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:27:04.882052+00:00
-- url     : https://prove2.me/submissions/84a8b9cd-8116-4309-83dd-5698091bcdf8

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InSOfParts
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
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open GlobalTheory GlobalTheory.RegEst
variable {e : ℕ} {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.RegEst
theorem _root_.solution {M : Man e} (F : An M ι N) (h₁ : CurvPart F) (h₂ : BdPart F) (h₃ : ClosePart F) : F.InS := by
  obtain ⟨s₁, hs₁, C₁, h₁⟩ := h₁
  obtain ⟨s₂, hs₂, C₂, h₂⟩ := h₂
  obtain ⟨s₃, hs₃, C₃, h₃⟩ := h₃
  refine ⟨min (min s₁ s₂) s₃, lt_min (lt_min hs₁ hs₂) hs₃, max (max C₁ C₂) C₃, fun u hu s hs hs' l hl σ => ?_⟩
  have a₁ : s ≤ s₁ := hs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a₂ : s ≤ s₂ := hs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a₃ : s ≤ s₃ := hs'.trans (min_le_right _ _)
  have b₁ : C₁ ≤ max (max C₁ C₂) C₃ := (le_max_left _ _).trans (le_max_left _ _)
  have b₂ : C₂ ≤ max (max C₁ C₂) C₃ := (le_max_right _ _).trans (le_max_left _ _)
  have b₃ : C₃ ≤ max (max C₁ C₂) C₃ := le_max_right _ _
  obtain ⟨k₁, k₂⟩ := h₁ _ b₁ u hu s hs a₁ l hl σ
  refine ⟨k₁, k₂, fun x => ⟨(h₂ _ b₂ u hu s hs a₂ l hl σ x).1, fun hx => ⟨(h₂ _ b₂ u hu s hs a₂ l hl σ x).2 hx, ?_⟩⟩⟩
  exact h₃ _ b₃ u hu s hs a₃ l hl σ x hx
end GlobalTheory.RegEst
