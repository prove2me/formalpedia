-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_TopHodge_common__9bbc179ab578
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:35.45685+00:00
-- url     : https://prove2.me/submissions/c41c35b5-1e5f-4892-9cd0-b893cefdb8a4

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_81.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalIsoOfIntegrallyClosedStatement
import Definitions.hex_5c.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundlesStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_34.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeDedekindTwistStatement
import Definitions.hex_5f.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateOmegaCoherentStatement
import Definitions.hex_97.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullbackStatement
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairingStatement
import Definitions.hex_a9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionWeilPullbackStatement
import Definitions.hex_64.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelCommonRefinementStatement
import Definitions.hex_f2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoordsStatement
import Definitions.hex_9e.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCptIffNormalSchemeStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_a6.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e9.hex_63.Thm_GlobalTheory_CompanionTheory_Relay_flag_model_common_refinement
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e1.hex_53.Thm_GlobalTheory_T_flag_model_common_refinement
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_2e.hex_df.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_pull
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TopHodge
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.TopHodge
theorem _root_.solution (Ω : Type) [Field Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel ℤ x)
    (B₁ : Type) [Finite B₁] (E₁ : Type) [AddCommGroup E₁] [Module Ω E₁] [FiniteDimensional Ω E₁]
    (L₁ : B₁ → Lat M.ξ E₁) (B₂ : Type) [Finite B₂] (E₂ : B₂ → Type) [∀ b, AddCommGroup (E₂ b)]
    [∀ b, Module Ω (E₂ b)] [∀ b, FiniteDimensional Ω (E₂ b)] (L₂ : ∀ b, Lat M.ξ (E₂ b))
    (h₁ : ∀ b, (L₁ b).IsCohOn Set.univ) (h₂ : ∀ b, (L₂ b).IsCohOn Set.univ)
    (s₁ : ∀ b p, Submodule.span Ω (L₁ b p : Set E₁) = ⊤) (s₂ : ∀ b p, Submodule.span Ω (L₂ b p : Set (E₂ b)) = ⊤) :
    ∃ (κ' : Type) (_ : Finite κ') (y : κ' → Ω) (M' : PModel ℤ y) (f : M'.X ⟶ M.X),
      GlobalTheory.CompanionTheory.Ar.Dominates M'.ξ M.ξ f (RingHom.id Ω) ∧ Flat.NormalCpt M'.ξ ∧ (∀ p' : Cpt M'.ξ, ∃ l, InChart M'.ξ x l p') ∧
      (∀ b, ((L₁ b).pull M'.ξ f (AddMonoidHom.id E₁)).IsVB (Module.finrank Ω E₁) ⊤) ∧
      (∀ b, ((L₂ b).pull M'.ξ f (AddMonoidHom.id (E₂ b))).IsVB (Module.finrank Ω (E₂ b)) ⊤) ∧
      ∀ p : Cpt M.ξ, (∀ b, ∃ (r : ℕ) (g : Fin r → E₁), (L₁ b).IsFrameAt g p) →
        (∀ b, ∃ (r : ℕ) (g : Fin r → E₂ b), (L₂ b).IsFrameAt g p) → NormAt M'.ξ f (RingHom.id Ω) p := by
  let F : B₁ ⊕ B₂ → Type := fun b => match b with
    | .inl _ => E₁
    | .inr b => E₂ b
  letI iA : ∀ b, AddCommGroup (F b) := fun b => match b with
    | .inl _ => inferInstanceAs (AddCommGroup E₁)
    | .inr b => inferInstanceAs (AddCommGroup (E₂ b))
  letI iM : ∀ b, Module Ω (F b) := fun b => match b with
    | .inl _ => inferInstanceAs (Module Ω E₁)
    | .inr b => inferInstanceAs (Module Ω (E₂ b))
  let L : ∀ b, Lat M.ξ (F b) := fun b => match b with
    | .inl b => L₁ b
    | .inr b => L₂ b
  haveI iF : ∀ b, FiniteDimensional Ω (⊤ : Submodule Ω (F b)) := fun b => match b with
    | .inl _ => inferInstanceAs (FiniteDimensional Ω (⊤ : Submodule Ω E₁))
    | .inr b => inferInstanceAs (FiniteDimensional Ω (⊤ : Submodule Ω (E₂ b)))
  obtain ⟨c₀, hc₀⟩ := M.tie.cover ⟨genPt M.ξ, specializes_rfl⟩
  obtain ⟨κ', hκ', y, M', f, hd, hn, hch, hvb, hnorm⟩ := GlobalTheory.T.flag_model_common_refinement ℤ Ω κ x M Unit (fun _ => κ) (fun _ => x)
    (B₁ ⊕ B₂) F L (fun _ => ⊤) (fun _ => ⟨c₀, hc₀.1⟩)
    (fun b => match b with
      | .inl b => h₁ b
      | .inr b => h₂ b)
    (fun b => match b with
      | .inl b => s₁ b
      | .inr b => s₂ b)
  refine ⟨κ', hκ', y, M', f, hd, hn, hch (), fun b => ?_, fun b => ?_, fun p g₁ g₂ => hnorm p (fun _ => M.tie.cover p)
    fun b => match b with
      | .inl b => g₁ b
      | .inr b => g₂ b⟩
  · rw [← finrank_top Ω E₁]; exact hvb (.inl b)
  · rw [← finrank_top Ω (E₂ b)]; exact hvb (.inr b)
end GlobalTheory.CompanionTheory.Ar.TopHodge
