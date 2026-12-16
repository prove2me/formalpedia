-- Prove2me | solution 1 for GlobalTheory.T.howe_duality_finite_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:22.673074+00:00
-- url     : https://prove2.me/submissions/c2e1024d-78bb-40f8-b1b9-0a8ec6bce7fe

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper
import Definitions.hex_a2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHom
import Definitions.hex_6a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityForClosure
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityFiniteOfUnitary
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_62.hex_f3.Thm_GlobalTheory_HoweAdelic_mem_UAtGrp
import Theorems.hex_f9.hex_74.Thm_GlobalTheory_HoweLocal_howeDualityFor_closure
import Theorems.hex_15.hex_a8.Thm_GlobalTheory_HoweLocal_mem_UAtGrp
import Theorems.hex_a2.hex_82.Thm_GlobalTheory_HoweTrivial_chain_bounded_and_sup_proper
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_98.hex_1d.Thm_GlobalTheory_TensUniq_eq_of_tens_eq
import Theorems.hex_9d.hex_fa.Thm_GlobalTheory_ThK_LocalHom_exists_localHom
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fc.hex_9e.Thm_PI_KoszulExact_uniq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory.HoweAdelic
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.Published.HoweDualityUnitary → GlobalTheory.Published.HoweDualityFinite := by
  intro hP hH F E _ _ _ _ _ σ hcm n d X W M ψ χX χW om hψ hX hXd hW hWd hrX hrW hhX hhW hwe v hv
  have memX : ∀ g, g ∈ Subgroup.closure (UAt σ X (evFin F v)) ↔ g ∈ UAt σ X (evFin F v) := fun g =>
    ⟨fun hg => (mem_UAtGrp σ X _ g).1 ((Subgroup.closure_le (K := UAtGrp σ X (evFin F v))).2
      (fun x hx => (mem_UAtGrp σ X _ x).2 hx) hg), fun hg => Subgroup.subset_closure hg⟩
  have memW : ∀ h, h ∈ Subgroup.closure (UAt σ W (evFin F v)) ↔ h ∈ UAt σ W (evFin F v) := fun h =>
    ⟨fun hh => (mem_UAtGrp σ W _ h).1 ((Subgroup.closure_le (K := UAtGrp σ W (evFin F v))).2
      (fun x hx => (mem_UAtGrp σ W _ x).2 hx) hh), fun hh => Subgroup.subset_closure hh⟩
  obtain ⟨om', hact⟩ := GlobalTheory.ThK.LocalHom.exists_localHom F E σ n d X W M ψ χX χW om hψ hwe v
  have hHD := GlobalTheory.HoweLocal.howeDualityFor_closure hP hH F E σ hcm n d X W M ψ χX χW om hψ hX hXd hW hWd hrX hrW hhX hhW
    hwe v hv om' hact
  have hpres : ∀ x, ∀ φ ∈ SB (Fin n × Fin d → Fv F v), om' x φ ∈ SB _ := fun x φ hφ => (hact x.1 x.2 φ hφ).1
  obtain ⟨⟨L, hL⟩, hsum⟩ := GlobalTheory.HoweTrivial.chain_bounded_and_sup_proper om' hHD hpres
  have uniq : ∀ (T : ((Fin n × Fin d → AF F) → ℂ) → (Fin n × Fin d → AF F) → ℂ) (φ φ₁ φ₂ : (Fin n × Fin d → Fv F v) → ℂ),
      φ ∈ SB _ → Acts (evFin F v) T φ φ₁ → Acts (evFin F v) T φ φ₂ → φ₁ = φ₂ := fun T φ φ₁ φ₂ hφ h1 h2 =>
    GlobalTheory.TensUniq.eq_of_tens_eq v φ φ₁ φ₂ hφ fun r hr => (h1 r hr).symm.trans (h2 r hr)
  have haug : augAt om v = locAug om' := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro z ⟨g, hg, φ, hφ, φ₁, hφ₁, hA, rfl⟩
      have h2 := (hact ⟨g, (memX g).2 hg⟩ 1 φ hφ).2
      rw [show ((1 : Subgroup.closure (UAt σ W (evFin F v))) : UA σ W.J) = 1 from rfl] at h2
      rw [uniq _ φ φ₁ _ hφ hA h2]
      exact Submodule.subset_span ⟨⟨g, (memX g).2 hg⟩, φ, hφ, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro z ⟨g, φ, hφ, rfl⟩
      have h2 := hact g 1 φ hφ
      exact Submodule.subset_span ⟨g.1, (memX _).1 g.2, φ, hφ, _, h2.1, h2.2, rfl⟩
  have hsub : ∀ N, ThetaSub om v N ↔ IsLocSub om' N := by
    intro N
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨haug ▸ h1, h2, fun h φ hφ => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨haug ▸ h1, h2, ?_⟩⟩
    · have h4 := hact 1 h φ (h2 hφ)
      exact h3 h.1 ((memW _).1 h.2) φ hφ _ h4.1 h4.2
    · intro h hh φ hφ φ₁ hφ₁ hA
      have h4 := hact 1 ⟨h, (memW h).2 hh⟩ φ (h2 hφ)
      rw [uniq _ φ φ₁ _ (h2 hφ) hA h4.2]
      exact h3 ⟨h, (memW h).2 hh⟩ φ hφ
  refine ⟨⟨L, fun m N hN hT => hL m N hN fun i => (hsub _).1 (hT i)⟩, fun N N' h h' hN hN' => ?_⟩
  exact hsum N N' ((hsub N).1 h) ((hsub N').1 h') hN hN'
end _root_.GlobalTheory.T
