-- Prove2me | solution 2 for GlobalTheory.StabUnfold.real_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:31.80104+00:00
-- url     : https://prove2.me/submissions/2e4f49bf-51dc-4691-8abb-5a8d392213eb

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_49.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpenStatement
import Definitions.hex_ef.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelicStatement
import Definitions.hex_47.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SecondCountableFiniteAdelicUnitaryPointsStatement
import Definitions.hex_e5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSigmaFiniteHaarFiniteAdelicUnitaryStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableLintegralCosetEqOneClosedSubgrouStatement
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTransitiveAdelicUnitLengthVectorsStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
import Definitions.hex_f8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityUnfoldSubgroupStatement
import Definitions.hex_fc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuousStatement
import Definitions.hex_3e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureQuotientUnitaryJVectorStabiliserStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_3d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthComplementUnitVectorSameFieldsStatement
import Definitions.hex_cb.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralTsumCosetsFundamentalDomainEqCovolStatement
import Definitions.hex_78.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianTermMeasurableAndStabilizerInvariantStatement
import Definitions.hex_8d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMassOneCutoffDoubleCosetIntegralStatement
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdMulFintypeProductStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConjStatement
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrthComplementOfUnitVectorAtRealPlaceStatement
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosetsStatement
import Definitions.hex_bd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicOrthogonalStabilizerEmbeddingStatement
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsClosedEmbeddingOrthogonalUnitaryRealPlaceStatement
import Definitions.hex_bb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImageRationalOrthComplementUnitaryEqRationalStabStatement
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemCongruenceLevelIffOrthEmbeddingStatement
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianSumStabiliserUnfolding
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_97.hex_6c.Thm_GlobalTheory_T_gauge_measure_quotient_unitaryJ_vector_stabiliser
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_T_riemannianHaarGauge_exists_pos_unique
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabUnfold
namespace GlobalTheory.StabUnfold
theorem _root_.solution {n m : ℕ} (ε : Fin n → Bool) (ε' : Fin m → Bool) (s : Bool) (x₀ : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (j : Formalism.REAL.UJ ε' →* Formalism.REAL.UJ ε) (hn : m + 1 = n)
    (h1 : qEps ε x₀ = sgn ℝ s) (h2 : star x₀ ᵥ* (Formalism.REAL.Jm ε * B) = 0)
    (h3 : Bᴴ * Formalism.REAL.Jm ε * B = Formalism.REAL.Jm ε')
    (h4 : ∀ g, uMat (j g) *ᵥ x₀ = x₀ ∧ uMat (j g) * B = B * uMat g) (c c' : ℝ) (hc : IsGauge ε c)
    (hc' : IsGauge ε' c') (b : Formalism.REAL.UJ ε → ENNReal) (hb : Measurable b)
    (hb1 : ∀ g, ∫⁻ h, b (j h * g) ∂(Formalism.REAL.muG ε') = 1) :
    ENNReal.ofReal c * ∫⁻ g, ENNReal.ofReal (gauss ((uMat g)⁻¹ *ᵥ x₀)) * b g ∂(Formalism.REAL.muG ε) =
      ENNReal.ofReal c' * ENNReal.ofReal (2 ^ n * gaussDens ε (sgn ℝ s)) := by
  subst hn
  obtain ⟨c₀, h0, -, hu⟩ := GlobalTheory.T.riemannianHaarGauge_exists_pos_unique m ε'
  have hpos : 0 < c' := hu c' hc' ▸ h0
  have hne : ENNReal.ofReal c' ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have hinv : (ENNReal.ofReal c')⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hne
  have hmul : ENNReal.ofReal c' * (ENNReal.ofReal c')⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top
  have key := GlobalTheory.T.gauge_measure_quotient_unitaryJ_vector_stabiliser m ε ε' s x₀ B j h1 h2 h3 h4 c c' hc hc'
    (fun g => (ENNReal.ofReal c')⁻¹ * b g) (hb.const_mul _) (fun g => by
      rw [lintegral_const_mul' _ _ hinv, hb1, mul_one, hmul])
  rw [← key]
  simp_rw [mul_left_comm _ (ENNReal.ofReal c')⁻¹]
  rw [lintegral_const_mul' _ _ hinv, mul_left_comm _ (ENNReal.ofReal c')⁻¹, ← mul_assoc (ENNReal.ofReal c'),
    hmul, one_mul]
end GlobalTheory.StabUnfold
