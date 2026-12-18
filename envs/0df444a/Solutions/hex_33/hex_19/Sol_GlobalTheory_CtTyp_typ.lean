-- Prove2me | solution 1 for GlobalTheory.CtTyp.typ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:22:57.708063+00:00
-- url     : https://prove2.me/submissions/70439fb0-95f1-4678-8be8-e2854dc4bc35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOne
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExistsStatement
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralAltBis
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBoundStatement
import Definitions.hex_38.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralsContinuousAutomorphicStatement
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumFirstStatement
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumSecondStatement
import Definitions.hex_c4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariantStatement
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbsStatement
import Definitions.hex_d6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlacesStatement
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanish
import Theorems.hex_fa.hex_7e.Thm_GlobalTheory_CtTyp_typ_of_local
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_T_character_polynomial_coefficients_invariant
import Theorems.hex_e6.hex_2e.Thm_GlobalTheory_T_constant_term_polynomial_datum_first
import Theorems.hex_8e.hex_6f.Thm_GlobalTheory_T_constant_term_polynomial_datum_second
import Theorems.hex_85.hex_e4.Thm_GlobalTheory_T_constant_term_unipotent_integral_alt
import Theorems.hex_d9.hex_fd.Thm_GlobalTheory_T_constant_term_unipotent_integral_bound
import Theorems.hex_23.hex_49.Thm_GlobalTheory_T_continuous_levi_idele_hom_exists
import Theorems.hex_59.hex_c8.Thm_GlobalTheory_T_hecke_character_unramified_at_good_places
import Theorems.hex_61.hex_54.Thm_GlobalTheory_T_places_above_and_nontrivial_abs
import Theorems.hex_a1.hex_01.Thm_GlobalTheory_T_theta_integrals_continuous_automorphic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CtTyp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.CtTyp
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → (∀ Φ ∈ PolData B G.M, ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J, ∀ (N K : ℕ) (χ : Fin N → (AE F E)ˣ →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ), Function.Injective χ → (∀ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m → ∫ u in 𝓕, G.M.I om Φ (u.1 * (m * h)) ∂μ = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * ((Real.log (absE F E t : ℝ) : ℝ) : ℂ) ^ (k : ℕ)) → ∀ i k, c i k ≠ 0 → (k : ℕ) = 0 ∧ ((∀ t, ((χ i t : ℂˣ) : ℂ) = (X.α t : ℂ) * (((absE F E t : ℝ) ^ ((a' : ℝ) / 2) : ℝ) : ℂ)) ∨ (∀ t, ((χ i t : ℂˣ) : ℂ) = (X.β t : ℂ) * (((absE F E t : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ)))) ∧ ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ h : UA σ G.W.J, ∀ (N K : ℕ) (χ : Fin N → (AE F E)ˣ →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ), Function.Injective χ → (∀ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m → ∫ u in 𝓕, G.M'.I om' Φ' (u.1 * (m * h)) ∂μ = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * ((Real.log (absE F E t : ℝ) : ℝ) : ℂ) ^ (k : ℕ)) → ∀ i k, c i k ≠ 0 → (k : ℕ) = 0 ∧ ((∀ t, ((χ i t : ℂˣ) : ℂ) = (X.α t : ℂ) * (((absE F E t : ℝ) ^ ((a' : ℝ) / 2) : ℝ) : ℂ)) ∨ (∀ t, ((χ i t : ℂˣ) : ℂ) = (X.β t : ℂ) * (((absE F E t : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ))) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH
  obtain ⟨mt, hmc, hml, hmr, hmn⟩ := GlobalTheory.T.continuous_levi_idele_hom_exists F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH
  obtain ⟨hth, hth'⟩ := GlobalTheory.T.theta_integrals_continuous_automorphic hKP F E σ B a a' G X om om' hT
  have hv : ∃ v, X.Good v := ⟨B.v₁, hT.chars.good⟩
  have hP := GlobalTheory.T.places_above_and_nontrivial_abs F E
  have hG := GlobalTheory.T.hecke_character_unramified_at_good_places hKP F E σ B a a' G X om om' hT
  refine ⟨fun Φ hΦ μ 𝓕 hμ h𝓕 h1 h N K χ c hinj hexp => ?_, fun Φ' hΦ' μ 𝓕 hμ h𝓕 h1 h N K χ c hinj hexp => ?_⟩
  · exact typ_of_local mt hmc hml hmr hmn μ 𝓕 _
      (GlobalTheory.T.constant_term_unipotent_integral_alt F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH _ (hth Φ hΦ).1 (hth Φ hΦ).2 μ 𝓕 hμ h𝓕 h1)
      (GlobalTheory.T.constant_term_unipotent_integral_bound F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH _ (hth Φ hΦ).1 (hth Φ hΦ).2 μ 𝓕 hμ h𝓕 h1)
      (GlobalTheory.T.constant_term_polynomial_datum_first hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH Φ hΦ μ 𝓕 hμ h𝓕 h1)
      hv hP GlobalTheory.T.character_polynomial_coefficients_invariant hG h N K χ c hinj hexp
  · exact typ_of_local mt hmc hml hmr hmn μ 𝓕 _
      (GlobalTheory.T.constant_term_unipotent_integral_alt F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH _ (hth' Φ' hΦ').1 (hth' Φ' hΦ').2 μ 𝓕 hμ h𝓕 h1)
      (GlobalTheory.T.constant_term_unipotent_integral_bound F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH _ (hth' Φ' hΦ').1 (hth' Φ' hΦ').2 μ 𝓕 hμ h𝓕 h1)
      (GlobalTheory.T.constant_term_polynomial_datum_second hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH Φ' hΦ' μ 𝓕 hμ h𝓕 h1)
      hv hP GlobalTheory.T.character_polynomial_coefficients_invariant hG h N K χ c hinj hexp
end GlobalTheory.CtTyp
