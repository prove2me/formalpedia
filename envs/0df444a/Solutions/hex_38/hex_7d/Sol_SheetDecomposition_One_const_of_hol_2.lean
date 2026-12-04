-- Prove2me | solution 2 for SheetDecomposition.One.const_of_hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:00.734789+00:00
-- url     : https://prove2.me/submissions/0cb1cd8c-c47f-4940-aec2-dd9f55e1f77d

import Definitions.hex_ed.hex_3c.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceA
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_5b.hex_1e.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
import Theorems.hex_08.hex_28.Thm_SheetDecomposition_One_const_chart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_51.hex_56.Thm_GlobalTheory_AbelianProjective_exists_point
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_centre_mem
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_top_le_of_centre_mem
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_cpt_open_integral
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_OpenSubgroupScheme_exists_point
import Theorems.hex_d1.hex_07.Thm_GlobalTheory_PullLinear_exists_point
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_94.hex_58.Thm_PositivityTheory_Xgn_TensorDomain_exists_point
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b2.hex_51.Thm_SheetDecomposition_One_exists_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.One
open AlgebraicGeometry CategoryTheory Filter Topology Metric TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace SheetDecomposition.One
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) {X : Scheme.{0}} (s : X ⟶ Sp K) {Ω : Type} [Field Ω] [Algebra K Ω]
    (ξ : Sp Ω ⟶ X) (W : X.Opens) (F : (Sp ℂ ⟶ X) → ℂ) (d : ℕ) (hs : SmoothOfRelativeDimension d s)
    (hξs : ξ ≫ s = spMap (algebraMap K Ω)) (hξ : IsCptGen ξ) (hcl : ConstClosed K Ω)
    (hF : ∀ (m : ℕ) (T : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)), IsOpen T → IsPreconnected T → IsHolTo T y →
      (∀ b ∈ T, ⊤ ≤ y b ⁻¹ᵁ W) → ∀ b ∈ T, ∀ b' ∈ T, F (y b) = F (y b'))
    (x x' : Sp ℂ ⟶ X) (hx : x ≫ s = spMap σ) (hx' : x' ≫ s = spMap σ) (hxW : ⊤ ≤ x ⁻¹ᵁ W) (hxW' : ⊤ ≤ x' ⁻¹ᵁ W)
    (hc : genPt ξ ⤳ centre x) (hc' : genPt ξ ⤳ centre x') : F x = F x' := by
  haveI : Smooth s := SmoothOfRelativeDimension.smooth d s
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨Z, hZ, -, -⟩ := cpt_open_integral X Ω ξ hξ
  obtain ⟨V, hV, m, le⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := centre x) (U := W ⊓ Z)
    ⟨GagaRat.centre_mem hxW, (hZ _).2 hc⟩
  obtain ⟨V', hV', m', le'⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := centre x') (U := W ⊓ Z)
    ⟨GagaRat.centre_mem hxW', (hZ _).2 hc'⟩
  obtain ⟨z, hz, hzV⟩ := exists_point σ s (V ⊓ V') (q := genPt ξ) ⟨hc.mem_open V.isOpen m, hc'.mem_open V'.isOpen m'⟩
  have e := const_chart σ s ξ V hV F d hs hξs hξ hcl (fun q hq => (hZ q).1 (le hq).2)
    (fun n T y h1 h2 h3 h4 => hF n T y h1 h2 h3 fun b hb p hp => (le (h4 b hb hp)).1) x z hx hz
    (GagaRat.top_le_of_centre_mem m) fun p hp => (hzV hp).1
  have e' := const_chart σ s ξ V' hV' F d hs hξs hξ hcl (fun q hq => (hZ q).1 (le' hq).2)
    (fun n T y h1 h2 h3 h4 => hF n T y h1 h2 h3 fun b hb p hp => (le' (h4 b hb hp)).1) x' z hx' hz
    (GagaRat.top_le_of_centre_mem m') fun p hp => (hzV hp).2
  exact e.trans e'.symm
end SheetDecomposition.One
