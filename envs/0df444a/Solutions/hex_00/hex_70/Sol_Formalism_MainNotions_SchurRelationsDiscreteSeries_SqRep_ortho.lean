-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep.ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:15.59759+00:00
-- url     : https://prove2.me/submissions/b9e1afe4-a260-45f7-a669-5c0cebade2f3

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_5c.hex_48.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_integrable
import Theorems.hex_2e.hex_73.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_II_inv
import Theorems.hex_6e.hex_a0.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_exists_scalar
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_c7.hex_7c.Thm_Formalism_FourierDecayAlt_P_B2x9_II_inv
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_39.hex_ed.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_pow
import Theorems.hex_d9.hex_46.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_one
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_62.hex_08.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_one
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
import Theorems.hex_7e.hex_08.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_one_6713af968f81
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure G} {σ : G → (H →L[ℂ] H)}
open Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
theorem _root_.solution [Nontrivial H] [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure] (h : SqRep μ σ) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : H,
      Integrable (fun g => ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ) μ ∧
      ∫ g, ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ ∂μ = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ) := by
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have hN : (0 : ℝ) < ‖e‖ ^ 2 := by positivity
  have hee : ⟪e, e⟫_ℂ = ((‖e‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  choose z hz using h.exists_scalar

  set J : ℝ := ∫ g, ‖⟪e, σ g e⟫_ℂ‖ ^ 2 ∂μ with hJ
  have hIJ : II μ σ e e e e = (J : ℂ) := by
    unfold II
    rw [hJ, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show ⟪e, σ g e⟫_ℂ * star ⟪e, σ g e⟫_ℂ = ((‖⟪e, σ g e⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
    have := RCLike.mul_conj (⟪e, σ g e⟫_ℂ)
    rw [show star ⟪e, σ g e⟫_ℂ = (starRingEnd ℂ) ⟪e, σ g e⟫_ℂ from rfl, this]
    norm_cast
  have hcontc : Continuous fun g => ‖⟪e, σ g e⟫_ℂ‖ ^ 2 :=
    ((continuous_const.inner (h.cont e)).norm).pow 2
  have hint : Integrable (fun g => ‖⟪e, σ g e⟫_ℂ‖ ^ 2) μ := by
    have := (h.integrable e e e e).norm
    refine this.congr (Eventually.of_forall fun g => ?_)
    show ‖⟪e, σ g e⟫_ℂ * star ⟪e, σ g e⟫_ℂ‖ = ‖⟪e, σ g e⟫_ℂ‖ ^ 2
    rw [norm_mul, norm_star, sq]
  have hJpos : 0 < J := by
    have h0 : 0 ≤ J := integral_nonneg fun g => by positivity
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have h2 := (integral_eq_zero_iff_of_nonneg (fun g => by positivity) hint).1 h1.symm
      have h3 : (fun g => ‖⟪e, σ g e⟫_ℂ‖ ^ 2) = fun _ => (0 : ℝ) :=
        (hcontc.ae_eq_iff_eq μ (continuous_const (y := (0 : ℝ)))).1 h2
      have h4 : ‖⟪e, σ 1 e⟫_ℂ‖ ^ 2 = (0 : ℝ) := congrFun h3 1
      rw [h.one, one_apply_eq_self, hee] at h4
      have h5 : ‖((‖e‖ ^ 2 : ℝ) : ℂ)‖ = ‖e‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hN.le]
      rw [h5] at h4
      have : 0 < (‖e‖ ^ 2) ^ 2 := by positivity
      linarith
  have hNc : ((‖e‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'

  have hzw : ∀ w w', z w w' * ((‖e‖ ^ 2 : ℝ) : ℂ) = z e e * ⟪w, w'⟫_ℂ := by
    intro w w'
    rw [← hee, ← hz w w' e e, h.II_inv, hz e e w' w]
  have hzee : z e e * ((‖e‖ ^ 2 : ℝ) : ℂ) = (J : ℂ) := by rw [← hee, ← hz e e e e, hIJ]
  refine ⟨(‖e‖ ^ 2) ^ 2 / J, by positivity, fun v w v' w' => ⟨h.integrable v w v' w', ?_⟩⟩
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJpos.ne'
  have key : II μ σ v w v' w' = z w w' * ⟪v', v⟫_ℂ := hz w w' v v'
  show II μ σ v w v' w' = _
  rw [key]
  have e1 : z w w' = z e e * ⟪w, w'⟫_ℂ / ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hzw]; field_simp
  have e2 : z e e = (J : ℂ) / ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hzee]; field_simp
  rw [e1, e2]
  push_cast
  have hne : ((‖e‖ : ℝ) : ℂ) ≠ 0 := by
    have : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
    exact_mod_cast this
  field_simp
end Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
