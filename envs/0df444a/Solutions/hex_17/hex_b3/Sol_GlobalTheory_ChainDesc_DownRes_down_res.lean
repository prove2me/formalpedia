-- Prove2me | solution 1 for GlobalTheory.ChainDesc.DownRes.down_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:39:43.924745+00:00
-- url     : https://prove2.me/submissions/01584ab9-6a16-4996-8258-f8b7790c029c

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverCompat
import Theorems.hex_3d.hex_03.Thm_GlobalTheory_ChainDesc_DownRes_span_pullbackSections
import Theorems.hex_81.hex_a8.Thm_GlobalTheory_ChainDesc_DownRes_resM_pull
import Theorems.hex_d9.hex_64.Thm_GlobalTheory_ChainDesc_DownRes_sq_of_span
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_eb.hex_84.Thm_GlobalTheory_ChainDesc_IsCov_isAffineOpen
import Theorems.hex_db.hex_53.Thm_GlobalTheory_ChainDesc_IsCov_map_cst
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_df.hex_d2.Thm_GlobalTheory_QCoh_res_res_ring
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_e8.Thm_GlobalTheory_RingChain_MapDown_map_down
import Theorems.hex_5c.hex_26.Thm_GlobalTheory_RingChain_MapDown_mv_one
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.DownRes
set_option maxHeartbeats 800000
namespace GlobalTheory.ChainDesc.DownRes
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) (B B' : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (C : ChainsBp p h o Lie Om π γ) (f : GlobalTheory.Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp), Lie.V.IsQuasicoherent → Om.V.IsQuasicoherent → IsSys C M → IsCov f g → ∀ (U U' : AffOp B.X) (hle : U'.1 ≤ U.1) (S : Set (Γ(Om.V, U.1) × (C U).L 0)) (S' : Set (Γ(Om.V, U'.1) × (C U').L 0)) (D : ChainUp p h o Lie Om π γ f (f.f ⁻¹ᵁ U.1)) (D' : ChainUp p h o Lie Om π γ f (f.f ⁻¹ᵁ U'.1)), IsDown C f g U S D → IsDown C f g U' S' D' → Submodule.span Γ(B.X, U.1) {w | ∃ s ∈ S, s.1 = w ∧ ∃ s' ∈ S', s'.1 = resM Om.V hle w ∧ s'.2.1 = piMap (AffOp.res hle) (Fin h) s.2.1} = ⊤ → ResMap (f.f.preimage_mono hle) D D' := by
  intro O _ _ _ p B B' Λ _ h o Lie Om π γ M C f g hL hO hS hC U U' hle S S' D D' k k' hsp
  obtain ⟨l₁, m₁, hl₁, -, H₁, -, hb, hρ₁, -, -⟩ := k
  obtain ⟨l₂, m₂, hl₂, -, H₂, hm, -, hρ₂, hd, hp⟩ := k'
  obtain ⟨-, l, m, hl, -, H⟩ := hS.1 U U' hle
  have hc : ∀ a, AffOp.res hle (g U a) = g U' (resG B'.X (f.f.preimage_mono hle) a) := fun a =>
    (hC.2.2.2.2 U U' hle a).symm
  unfold ResMap
  refine GlobalTheory.RingChain.MapDown.map_down p h o _ _ _ _ (g U) (g U') (resG B'.X (f.f.preimage_mono hle)) (AffOp.res hle)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D D' (C U) (C U') 1 l₁ m₁ l₂.toAddMonoidHom m₂ l m (resM ((pullA f.f).obj Lie).V (f.f.preimage_mono hle))
    (resSl _ (f.f.preimage_mono hle)) _ (RingHom.ext hc) ?_ (hC.map_cst U' π) hd hp (fun n hn x => (hm n hn x).2) hb
    H₁ H₂ H ?_ (span_pullbackSections f.f Om.V (hC.isAffineOpen U) U.2.1 le_rfl _ hsp) ?_
  · exact res_res_ring _ _ _
  · refine sq_of_span hc l₁ l₂ (resSl _ (f.f.preimage_mono hle)) l (span_pullbackSections f.f Lie.V (hC.isAffineOpen U)
      U.2.1 le_rfl _ Submodule.span_univ) ?_
    rintro _ ⟨s, -, rfl⟩
    exact (congrArg l (hl₁ s)).trans ((hl s).trans ((hl₂ _).symm.trans (congrArg l₂ (resM_pull f.f Lie.V hle s).symm)))
  · intro w hw
    obtain ⟨w₀, ⟨s, hs, e₀, s', hs', e₁, e₂⟩, ew⟩ := hw
    subst e₀
    subst ew
    obtain ⟨x, hx, kx⟩ := hρ₁ s hs
    obtain ⟨x', hx', kx'⟩ := hρ₂ s' hs'
    refine ⟨x, x', ?_, kx, ?_⟩
    · rw [GlobalTheory.RingChain.MapDown.mv_one]
      funext i
      refine hC.2.2.1 U' ?_
      rw [← hc]
      have a := congrFun (hx'.trans e₂) i
      rw [← hx] at a
      exact a
    · rw [e₁] at kx'
      exact (congrArg D'.ρ (resM_pull f.f Om.V hle s.1)).trans kx'
end GlobalTheory.ChainDesc.DownRes
