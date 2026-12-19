-- Prove2me | solution 1 for GlobalTheory.ThK.unfoldCTBigCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T23:23:21.838483+00:00
-- url     : https://prove2.me/submissions/44da3027-32ef-4456-9b05-f56ca93bbbfa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_65.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslationStatement
import Definitions.hex_67.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroIsotropicIntegralStatement
import Definitions.hex_c7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosureStatement
import Definitions.hex_00.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenThetaTriplesStatement
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralUnimodularStatement
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralStabilizer
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_83.hex_6c.Thm_GlobalTheory_ConeDom_dom
import Theorems.hex_a7.hex_15.Thm_GlobalTheory_T_config_a_eigen_integral_unimodular
import Theorems.hex_dc.hex_4b.Thm_GlobalTheory_T_config_a_eigen_theta_triples
import Theorems.hex_6c.hex_4b.Thm_GlobalTheory_T_exists_fundamental_domain_closure
import Theorems.hex_5d.hex_25.Thm_GlobalTheory_T_exists_isotropic_vector_translation
import Theorems.hex_3b.hex_15.Thm_GlobalTheory_T_exists_nonzero_isotropic_integral
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory GlobalTheory.ThK
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
      ∃ C : ℂ, C ≠ 0 ∧ ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
      ∀ Φ ∈ PolData B G.M, ∃ A₀ : UA σ G.W.J → ℂ, HasLaw G₁.W H' X.β (((b + 2 : ℕ) : ℝ) / 2) A₀ ∧
        IsCT H' (G.M.I om Φ) (fun h => C * G₁.M.I om₁ (cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) (om (1, h) Φ)) 1 + A₀ h) := by
  intro hKP F E _ _ _ _ _ σ B b a' G G₁ H H' hc e he K μK μ hK hμK hμ
  obtain ⟨C₁, hC₁, hA⟩ := GlobalTheory.T.exists_nonzero_isotropic_integral hKP F E σ B b a' G G₁ H H' hc e he
  obtain ⟨C₂, hC₂, hB2⟩ := GlobalTheory.T.config_a_eigen_integral_unimodular hKP F E σ B b a' G G₁ H H' hc e he K μK μ hK hμK hμ
  refine ⟨C₁ * C₂, mul_ne_zero hC₁ hC₂, ?_⟩
  intro X om om' om₁ om₁' hT hT₁ Φ hΦ
  obtain ⟨γ, hγ⟩ := GlobalTheory.T.exists_isotropic_vector_translation F E σ B b a' G G₁ H H' hc X om om' hT
  obtain ⟨𝓓, h𝓓⟩ := GlobalTheory.T.exists_fundamental_domain_closure F E σ B b a' G G₁ H H' hc X om om' hT
  obtain ⟨A₀, hA₀, hCT⟩ := hA γ hγ X om om' om₁ om₁' hT hT₁ Φ hΦ
  refine ⟨A₀, hA₀, ?_⟩
  have hfun : (fun h => C₁ * ∫ g in G.M.dom, ∑' x, thetaSum F (e (G.M.co.rho B.ψ (shiftA H H' 1) (om (γ x * g, h) Φ))) ∂G.M.μ + A₀ h) =
      (fun h => C₁ * C₂ * G₁.M.I om₁ (cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) (om (1, h) Φ)) 1 + A₀ h) := by
    funext h
    rw [GlobalTheory.T.config_a_eigen_theta_triples hKP F E σ B b a' G G₁ H H' hc e he X om om' om₁ om₁' hT hT₁ γ hγ 𝓓 h𝓓 Φ hΦ h,
      hB2 X om om' om₁ om₁' hT hT₁ 𝓓 h𝓓 Φ hΦ h]
    ring
  rw [← hfun]; exact hCT
end GlobalTheory.ThK
