-- Prove2me | solution 1 for GlobalTheory.ThKCtFin.ctFinDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:51.977358+00:00
-- url     : https://prove2.me/submissions/ea80ae50-b421-4db7-aa67-d3f357fe3792

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwistStatement
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecompositionStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionMaximalCompactTwistStatement
import Definitions.hex_6f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleFiniteDecompositionStatement
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionTwistBoundedStatement
import Definitions.hex_aa.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneTwistConstantTerm
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_ThKCtFin_leviElt_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8c.hex_ff.Thm_GlobalTheory_T_adapted_plane_automorphic_function_twist
import Theorems.hex_c2.hex_45.Thm_GlobalTheory_T_automorphic_function_maximal_compact_twist
import Theorems.hex_c9.hex_f1.Thm_GlobalTheory_T_automorphic_function_twist_bounded
import Theorems.hex_46.hex_71.Thm_GlobalTheory_T_finite_dimensional_translates_decomposition
import Theorems.hex_96.hex_e3.Thm_GlobalTheory_T_idele_finite_decomposition
import Theorems.hex_fa.hex_75.Thm_GlobalTheory_ThKCtFin_ctLevi_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin
namespace GlobalTheory.ThKCtFin
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ (hσ : ∀ x, σ (σ x) = x) (c : E) (hc : c ≠ 0), σ c = -c → ∀ f : UA σ G.W.J → ℂ, (∃ K, IsMaxCpt σ (c • G.W.J.map σ) K ∧ IsAut σ (c • G.W.J.map σ) K (fun x => f ((toGAd hσ G.W.J hc).symm x))) → ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun s : (AE F E)ˣ => fun t => ctLevi σ G.W W₁ H' μ 𝓕 f h (t * s))) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 h
  have htr : ∀ b t, ctLevi σ G.W W₁ H' μ 𝓕 f h (b * t) = ctLevi σ G.W W₁ H' μ 𝓕 f (leviElt σ G.W W₁ H' b * h) t := by
    intro b t
    rw [ctLevi_apply, ctLevi_apply, mul_comm b t, leviElt_mul hT hA, mul_assoc]
  obtain ⟨U, hUo, hU⟩ := GlobalTheory.T.automorphic_function_maximal_compact_twist F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 h
  obtain ⟨C, hC⟩ := GlobalTheory.T.idele_finite_decomposition F E U hUo
  refine GlobalTheory.T.finite_dimensional_translates_decomposition (AE F E)ˣ (ctLevi σ G.W W₁ H' μ 𝓕 f h)
    (Set.range (Units.map (inclR (F := F) (AF F)).toMonoidHom)) {u | u ∈ U ∧ u ∈ idelesFin F E} (idelesInf F E) C
    ?_ ?_ ?_ ?_
  · rintro _ ⟨γ, rfl⟩ t
    exact GlobalTheory.T.adapted_plane_automorphic_function_twist hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 h γ t
  · rintro u ⟨hu, hu'⟩ t
    exact hU u hu hu' t
  · intro t
    obtain ⟨γ, c, hcC, a, ha, u, hu, hu', e⟩ := hC t
    exact ⟨_, ⟨γ, rfl⟩, c, hcC, a, ha, u, ⟨hu, hu'⟩, e⟩
  · intro b
    have e : (fun a : idelesInf F E => fun a' : idelesInf F E => ctLevi σ G.W W₁ H' μ 𝓕 f h (b * a' * a)) =
        fun a : idelesInf F E => fun a' : idelesInf F E =>
          ctLevi σ G.W W₁ H' μ 𝓕 f (leviElt σ G.W W₁ H' b * h) ((a' : (AE F E)ˣ) * a) := by
      funext a a'
      rw [mul_assoc, htr]
    rw [e]
    exact GlobalTheory.T.automorphic_function_twist_bounded hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA hσ c hc hcs f hf μ 𝓕 h1 h2 h3 _
end GlobalTheory.ThKCtFin
