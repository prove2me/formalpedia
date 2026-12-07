-- Prove2me | solution 2 for GlobalTheory.RecPkg.exists_package
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:17:43.068634+00:00
-- url     : https://prove2.me/submissions/df02a67a-1636-4d68-8e90-b0de750a0aef

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_13.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointsAllNormalisationsFamilyUnif
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUniformisationIsComplexUniformisation
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_d7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsInfEmb
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReindexUnitary
import Definitions.hex_c3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatCuspExpo
import Definitions.hex_49.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingFirstStatement
import Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingFourthStatement
import Definitions.hex_f7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingFifthStatement
import Definitions.hex_96.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatticeEmbeddingTraceForm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ca.hex_2e.Thm_GlobalTheory_FrameUnif_exists_framesOK
import Theorems.hex_f7.hex_84.Thm_GlobalTheory_FrameUnif_isUnf_built
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_7a.hex_29.Thm_GlobalTheory_MarkUnit_mark_frame_unit
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_17.hex_9d.Thm_GlobalTheory_RecDict_lat_cusp_expo
import Theorems.hex_35.hex_6f.Thm_GlobalTheory_RecModel_exists_recOK
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_78.hex_9f.Thm_GlobalTheory_T_exists_markSpec_of_recOK
import Theorems.hex_5a.hex_21.Thm_GlobalTheory_T_frame_uniform_embedding_fifth
import Theorems.hex_67.hex_84.Thm_GlobalTheory_T_frame_uniform_embedding_fourth
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RecPkg
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
set_option maxHeartbeats 1000000
namespace GlobalTheory.RecPkg
theorem _root_.solution : PartI → N1ab → N1c → ThetaUnifAV → Out.Laws → Out.Laws2 → GlobalTheory.Published.HasseNormSt → ∀ (D : D7) (Q : Par D), Q.Pins → (∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q) → ∀ (j : ℕ) (hj : InR D j) (σ : Q.c.F →+* ℂ), GoodEmb Q.c σ → ∀ io : (Q.Dw j).La →ₗ[𝓞 D.host.E] (Fin (D.sp.W j).rank → D.host.E), LatEmb (D.sp.W j) io → (∀ x y, (((Q.Dw j).EF x y : ℤ) : ℚ) = Algebra.trace ℚ D.host.E (-(-D.host.xi0) * herm (gmW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2)) (io x ∘ Fin.cast (D.sp.W_rank j hj.1 hj.2).symm) (io y ∘ Fin.cast (D.sp.W_rank j hj.1 hj.2).symm))) → ∀ Kf : Subgroup (GA D (D.sp.W j)), IsLevelK (D.sp.W j) (D.host.g 0 * D.host.g 1) Kf → ∃ (U : Unf (Q.Xo j) Q.c σ D.R.r) (dict : GA D (D.sp.W j) → Σ k, Frame (U.X k).Ψ D.R.r) (x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ) (th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsUnf U ∧ (∀ k la γ, (U.X k).χ la γ = 1) ∧ (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif (D.sp.W j) dict Kf th (D.sp.W_rank j hj.1 hj.2) ∧ (∀ g τ i, ‖dmin (U.X (dict g).1).Gm (dict g).2 τ i‖ = 1) ∧ (∀ g₀ : GA D (D.sp.W j), ∃ N ∈ 𝓝 g₀, ∃ (k : _) (x : GA D (D.sp.W j) → Frame (U.X k).Ψ _), ContinuousOn x N ∧ ∀ g ∈ N, x g ∈ (U.X k).dom ∧ ∃ γ ∈ (U.X k).Γ, dict g = ⟨k, lact γ (x g)⟩) ∧ (∀ k, ModelW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) (U.X k) ∧ IsOrthogonalFrame (U.X k) x₀) ∧ FJ.LatZ U.X (WeightFamilies.rho D j) ∧ FJ.CuNeF U.X (WeightFamilies.rho D j) ∧ FJ.ExpoMatch U.X 1 (WeightFamilies.rho D j) (D.host.g 0 * D.host.g 1) ∧ ∃ (g : ℕ) (e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin ((Q.Dw j).mult τ)) (F : FamilyUnif (Q.Xo j) (σ.comp (IntermediateField.inclusion Q.c.le).toRingHom) (fun i => relab Q.c σ (e i).1)) (ik : U.Comp → Fin F.n) (φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ), DictLat U (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) dict io e F ik φ th x₀ := by
  intro _ _ hN hTh hL hL2 hH D Q hQ hpq j hj σ hσ io hio hEF Kf hKf
  classical
  let g := Fintype.card (Σ τ : D.host.E →+* ℂ, Fin ((Q.Dw j).mult τ))
  let e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin ((Q.Dw j).mult τ) := (Fintype.equivFin _).symm
  have hty := (GlobalTheory.Relab.relab_good _ Q.H Q.l Q.c σ hσ).2.2.2 (Q.Dw j) g e
  have hρ : (σ.comp (IntermediateField.inclusion Q.c.le).toRingHom) (baseKA Q.l).ρ = Q.H.rt0 := hσ
  obtain ⟨F⟩ := hN _ Q.H (Q.Dw j) Q.l (Q.Xo j) _ g _ (hpq j) hρ hty
  obtain ⟨M, -, th, x₀, -, hneg, hall⟩ := GlobalTheory.RecModel.exists_recOK hH D Q hQ j hj _ g _ F hρ hty
  have hR := hall io hio hEF
  obtain ⟨un, hun⟩ := GlobalTheory.FrameUnif.exists_framesOK hL.secBaseChange hL2.secTwist _ Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c σ g e
    F _ M hσ hR.1 hneg
  have hU := GlobalTheory.FrameUnif.isUnf_built hL.secBaseChange _ Q.H (Q.Dw j) Q.l (Q.Xo j) Q.c σ g e F _ M un hσ hR.1 hneg hun
  have hG := GlobalTheory.T.exists_markSpec_of_recOK hH D Q hQ j hj _ g _ F hρ hty M io th x₀ hR
  have hex : ∀ h : GA D (D.sp.W j), ∃ p, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h p ∧
      ((∃ p, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h p ∧
        ∀ τ : (M.X p.1).Ψ, mat p.2 τ = x₀ τ.1) → ∀ τ : (M.X p.1).Ψ, mat p.2 τ = x₀ τ.1) := by
    intro h
    by_cases h' : ∃ p, MarkSpec M (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) io th x₀ h p ∧
        ∀ τ : (M.X p.1).Ψ, mat p.2 τ = x₀ τ.1
    · obtain ⟨p, hp, hp'⟩ := h'
      exact ⟨p, hp, fun _ => hp'⟩
    · obtain ⟨p, hp⟩ := hG h
      exact ⟨p, hp, fun h'' => (h' h'').elim⟩
  choose dict hd hb using hex
  obtain ⟨c1, c2, c3⟩ := GlobalTheory.RecDict.lat_cusp_expo hH D Q hQ j hj _ g _ F hρ hty M io th x₀ hR
  refine ⟨(GlobalTheory.FrameUnif.unfOf e F M un).toPj, dict, x₀, th, hU, hR.1.chi, hR.2.2.2.2.1,
    GlobalTheory.T.frame_uniform_embedding_fourth hTh hL D Q hQ j hj _ g _ F hρ hty M io th x₀ hR Kf hKf dict hd hb,
    fun h => (GlobalTheory.MarkUnit.mark_frame_unit D Q hQ j hj _ g _ F hρ hty M io th x₀ hR h _ (hd h)).2,
    GlobalTheory.T.frame_uniform_embedding_fifth hTh hL D Q hQ j hj _ g _ F hρ hty M io th x₀ hR dict hd,
    fun k => ⟨hR.2.1 k, hR.2.2.2.2.2 k⟩, c1, c2, c3, g, e, F, id, M.φ, ⟨hR.1.ef, fun k x => ?_⟩, hd⟩
  obtain ⟨Pm, h1, h2, h3, h4, -⟩ := hun.1 k x
  exact ⟨Pm, h1, h2, h3, h4⟩
end GlobalTheory.RecPkg
