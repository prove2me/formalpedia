-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcB.temperedBoundGL2_compact_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:54:12.173842+00:00
-- url     : https://prove2.me/submissions/02041aac-962a-4443-aac4-25c3d4a503db

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtensionStatement
import Definitions.hex_25.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtensionStatement
import Definitions.hex_2f.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGaloisStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisConjugateStatement
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Definitions.hex_fc.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBoundedStatement
import Definitions.hex_19.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenNormImageUnitsStatement
import Definitions.hex_66.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventuallyStatement
import Definitions.hex_7a.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtensionStatement
import Definitions.hex_be.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependenceStatement
import Definitions.hex_17.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNonvanishingCharacterStatement
import Definitions.hex_ad.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasurabilityStatement
import Definitions.hex_34.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisInvarianceStatement
import Definitions.hex_66.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerIntegrableQuadraticStatement
import Definitions.hex_87.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuousQuadraticStatement
import Definitions.hex_63.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportBoundQuadraticStatement
import Definitions.hex_7d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerCentralTwistStatement
import Definitions.hex_fa.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialCharacterExtensionStatement
import Definitions.hex_de.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2QuadraticWhittaker
import Theorems.hex_33.hex_e8.Thm_GlobalTheory_CompanionTheory_WcB_measurable_Wc
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_dd.hex_84.Thm_GlobalTheory_LBC_Inh_valuativeExtension
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a6.hex_3d.Thm_GlobalTheory_SmGL_modulus_pos
import Theorems.hex_38.hex_1a.Thm_GlobalTheory_T_weil_whittaker_diag_norm_le_sqrt_modulus_and_support
import Theorems.hex_a2.hex_3a.Thm_GlobalTheory_T_weil_whittaker_nontrivial_character_extension
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcB
namespace GlobalTheory.CompanionTheory.WcB
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] [CharZero F] (χ : AddChar F Circle), Continuous χ → χ ≠ 1 → ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E], Module.finrank F E = 2 → Continuous (algebraMap F E) → ∀ σ : E ≃ₐ[F] E, σ ≠ AlgEquiv.refl → ∀ (lam : ℂ) (c : Eˣ →* ℂˣ), IsUnit1 c → ∀ Φ ∈ GL2LocalData.SBc F E c, ∀ h₀ : GL (Fin 2) F, TemperedBoundGL2 (fun g => GL2LocalData.Wc χ σ (selfDualMeasure (GL2LocalData.chE E χ)) lam c Φ (g * h₀)) := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ h2 hal σ hσ lam c hc Φ hΦ h₀
  haveI : ValuativeExtension F E := GlobalTheory.LBC.Inh.valuativeExtension hal
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  haveI : Algebra.IsSeparable F E := inferInstance
  haveI : Fact (Module.finrank F E = 2) := ⟨h2⟩
  set μ := selfDualMeasure (GL2LocalData.chE E χ) with hμ
  have hmeas := measurable_Wc χ hχ hal σ hσ μ lam c hc Φ hΦ
  refine ⟨hmeas.comp (continuous_mul_right h₀).measurable, fun ε h0 h1 => ?_⟩
  obtain ⟨C0, B0, hC0, hB0, H0⟩ := GlobalTheory.T.weil_whittaker_diag_norm_le_sqrt_modulus_and_support F E χ σ μ lam c Φ hc hΦ.1 hΦ.2.1 h₀
  obtain ⟨C1, B1, hC1, hB1, H1⟩ := GlobalTheory.T.weil_whittaker_nontrivial_character_extension F E χ hχ hχ1 σ hσ μ lam c hc Φ hΦ.1 hΦ.2.1 h₀
  have hB : 0 < max B0 B1 := lt_max_of_lt_left hB0
  have hC : 0 ≤ max C0 C1 := le_max_of_le_left hC0
  refine ⟨max C0 C1 * (max B0 B1) ^ ε, max B0 B1, fun x y k hk => ?_⟩
  show ‖GL2LocalData.Wc χ σ μ lam c Φ (dg2 x y * k * h₀)‖ ≤ _ ∧ (GL2LocalData.Wc χ σ μ lam c Φ (dg2 x y * k * h₀) ≠ 0 → _)
  have hr : 0 < (modulus ((x / y : Fˣ) : F) : ℝ) := by
    exact_mod_cast modulus_pos (Units.ne_zero _)
  have key : ‖GL2LocalData.Wc χ σ μ lam c Φ (dg2 x y * k * h₀)‖ ≤
        max C0 C1 * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 : ℝ) ∧
      (GL2LocalData.Wc χ σ μ lam c Φ (dg2 x y * k * h₀) ≠ 0 → (modulus ((x / y : Fˣ) : F) : ℝ) ≤ max B0 B1) := by
    by_cases hz : (k * h₀).val 1 0 = 0
    · obtain ⟨a, b⟩ := H0 x y k hk hz
      exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)),
        fun h => (b h).trans (le_max_left _ _)⟩
    · obtain ⟨a, b⟩ := H1 x y k hk hz
      exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)),
        fun h => (b h).trans (le_max_right _ _)⟩
  refine ⟨?_, key.2⟩
  by_cases hW : GL2LocalData.Wc χ σ μ lam c Φ (dg2 x y * k * h₀) = 0
  · rw [hW, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hB.le _)) (Real.rpow_nonneg hr.le _)
  · have hle := key.2 hW
    have e : (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 : ℝ) =
        (modulus ((x / y : Fˣ) : F) : ℝ) ^ ε * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 - ε) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hpow : (modulus ((x / y : Fˣ) : F) : ℝ) ^ ε ≤ (max B0 B1) ^ ε :=
      Real.rpow_le_rpow hr.le hle h0.le
    calc ‖GL2LocalData.Wc χ σ μ lam c Φ (dg2 x y * k * h₀)‖
        ≤ max C0 C1 * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 : ℝ) := key.1
      _ = max C0 C1 * ((modulus ((x / y : Fˣ) : F) : ℝ) ^ ε * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 - ε)) := by
          rw [e]
      _ ≤ max C0 C1 * ((max B0 B1) ^ ε * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 - ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le _)) hC
      _ = max C0 C1 * (max B0 B1) ^ ε * (modulus ((x / y : Fˣ) : F) : ℝ) ^ (1 / 2 - ε) := by ring
end GlobalTheory.CompanionTheory.WcB
