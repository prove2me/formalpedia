-- Prove2me | solution 1 for GlobalTheory.ThK.CtInt.exists_domain_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:03:42.158583+00:00
-- url     : https://prove2.me/submissions/1b00c6b2-644b-4c53-8ebd-8ee876d8061e

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_9b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuousStatement
import Definitions.hex_94.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSetStatement
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExists
import Theorems.hex_e8.hex_bd.Thm_GlobalTheory_ThK_CtInt_integrableOn_of_invariant
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a8.hex_92.Thm_GlobalTheory_DoublingEv_IsTame_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_6d.hex_a6.Thm_GlobalTheory_T_pol_data_theta_integral_continuous
import Theorems.hex_87.hex_65.Thm_GlobalTheory_T_theta_lift_left_invariant
import Theorems.hex_03.hex_89.Thm_GlobalTheory_T_triple_adapted_plane_theta_integral
import Theorems.hex_8b.hex_a0.Thm_GlobalTheory_T_unipotent_compact_fundamental_set
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CtInt
attribute [local instance] GlobalTheory.ThK.CtInt.topRingAE'
namespace GlobalTheory.ThK.CtInt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ →
    ∃ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure ∧
      IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ ∧ μ 𝓕 = 1 ∧
      (∀ Φ ∈ PolData B G.M, ∀ h, IntegrableOn (fun u : unip σ G.W H' => G.M.I om Φ (u.1 * h)) 𝓕 μ) ∧
      ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ h, IntegrableOn (fun u : unip σ G.W H' => G.M'.I om' Φ' (u.1 * h)) 𝓕 μ := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hKP hT d₁ W₁ H' i₀ i₁ hH
  obtain ⟨μ, 𝓕, hμ, hF, h1⟩ := GlobalTheory.T.triple_adapted_plane_theta_integral F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.T.unipotent_compact_fundamental_set F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH
  obtain ⟨c1, c2⟩ := GlobalTheory.T.pol_data_theta_integral_continuous hKP F E σ B a a' G X om om' hT
  obtain ⟨r1, r2⟩ := GlobalTheory.T.theta_lift_left_invariant hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH
  have hfin : μ 𝓕 ≠ ⊤ := by rw [h1]; exact ENNReal.one_ne_top
  refine ⟨μ, 𝓕, hμ, hF, h1, ?_, ?_⟩
  · intro Φ hΦ h
    refine integrableOn_of_invariant (K := K) ?_ ?_ hK hcov μ hfin
    · exact (c1 Φ hΦ).comp ((continuous_mul_const h).comp continuous_subtype_val)
    · intro γ hγ u
      have hγ' : (γ : UA σ G.W.J) ∈ ratU σ G.W.J := Subgroup.mem_subgroupOf.mp hγ
      show G.M.I om Φ ((γ : UA σ G.W.J) * u.1 * h) = G.M.I om Φ (u.1 * h)
      rw [mul_assoc]; exact r1 Φ hΦ _ hγ' _
  · intro Φ hΦ h
    refine integrableOn_of_invariant (K := K) ?_ ?_ hK hcov μ hfin
    · exact (c2 Φ hΦ).comp ((continuous_mul_const h).comp continuous_subtype_val)
    · intro γ hγ u
      have hγ' : (γ : UA σ G.W.J) ∈ ratU σ G.W.J := Subgroup.mem_subgroupOf.mp hγ
      show G.M'.I om' Φ ((γ : UA σ G.W.J) * u.1 * h) = G.M'.I om' Φ (u.1 * h)
      rw [mul_assoc]; exact r2 Φ hΦ _ hγ' _
end GlobalTheory.ThK.CtInt
