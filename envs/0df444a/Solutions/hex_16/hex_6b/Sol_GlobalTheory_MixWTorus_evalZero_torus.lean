-- Prove2me | solution 1 for GlobalTheory.MixWTorus.evalZero_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:33:47.837157+00:00
-- url     : https://prove2.me/submissions/06705e14-57b5-4b45-869d-41d97c97dfbd

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairExtensionEigenStatement
import Definitions.hex_2d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairThetaIntegralStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairLocalFactorStatement
import Definitions.hex_14.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneSeesawIdentity
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_c0.hex_9c.Thm_GlobalTheory_T_skew_adapted_pair_extension_eigen
import Theorems.hex_b1.hex_17.Thm_GlobalTheory_T_skew_adapted_pair_local_factor
import Theorems.hex_a3.hex_10.Thm_GlobalTheory_T_skew_adapted_pair_theta_integral
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
noncomputable section
open GlobalTheory GlobalTheory.MixWTorus
namespace GlobalTheory.MixWTorus
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      ∀ t m, IsLevi (W₁ := W₁) H' t 1 m → ∀ Φ ∈ schA F (Fin n × Fin d),
        e (om (1, m) Φ) = ((χX t : ℂ) * (((absE F E t : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) • e Φ := by
  intro hPr F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hP₁ e he t m hm Φ hΦ
  by_cases h0 : ∃ Ψ ∈ schA F (Fin n × Fin d), e Ψ ≠ 0
  · obtain ⟨hmaps, hheis, hinv, hadm⟩ := GlobalTheory.T.skew_adapted_pair_extension_eigen F E σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hP₁ e he t m hm
    obtain ⟨k, hk⟩ := GlobalTheory.T.skew_adapted_pair_theta_integral hPr F E σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hP₁ e he _ hmaps hheis hinv hadm
    have hk' : ∀ Ψ ∈ schA F (Fin n × Fin d), e (om (1, m) Ψ) = k • e Ψ := fun Ψ hΨ => hk Ψ hΨ
    rw [← GlobalTheory.T.skew_adapted_pair_local_factor hPr F E σ B n d X W M χX χW om r s r' s' hP d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hP₁ e he t m hm k hk' h0]
    exact hk' Φ hΦ
  · push_neg at h0
    have h1 : om (1, m) Φ ∈ schA F (Fin n × Fin d) := (IsUWeilPair.isUSplitting hP.weil).pres (1, m) Φ hΦ
    rw [h0 _ h1, h0 _ hΦ, smul_zero]
end GlobalTheory.MixWTorus
