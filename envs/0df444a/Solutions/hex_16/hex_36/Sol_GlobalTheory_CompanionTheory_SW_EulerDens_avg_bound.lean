-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerDens.avg_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:15:17.453455+00:00
-- url     : https://prove2.me/submissions/3da1537f-cc94-4333-ba67-038a906f9419

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
namespace GlobalTheory.CompanionTheory.SW.EulerDens
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α) {U : Set α} (hU : MeasurableSet U)
    (hfin : μ U ≠ ∞) (D : α → ℝ) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hD : ∀ y ∈ U, |D y - c| ≤ ε) :
    |(∫⁻ y in U, ENNReal.ofReal (D y) ∂μ).toReal - c * (μ U).toReal| ≤ ε * (μ U).toReal := by
  have hup : ∫⁻ y in U, ENNReal.ofReal (D y) ∂μ ≤ ENNReal.ofReal (c + ε) * μ U := by
    calc ∫⁻ y in U, ENNReal.ofReal (D y) ∂μ ≤ ∫⁻ _ in U, ENNReal.ofReal (c + ε) ∂μ :=
          setLIntegral_mono' hU fun y hy =>
            ENNReal.ofReal_le_ofReal (by have := abs_le.1 (hD y hy); linarith)
      _ = _ := by rw [setLIntegral_const]
  have hlo : ENNReal.ofReal (c - ε) * μ U ≤ ∫⁻ y in U, ENNReal.ofReal (D y) ∂μ := by
    calc ENNReal.ofReal (c - ε) * μ U = ∫⁻ _ in U, ENNReal.ofReal (c - ε) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hU fun y hy =>
            ENNReal.ofReal_le_ofReal (by have := abs_le.1 (hD y hy); linarith)
  have hne : ∫⁻ y in U, ENNReal.ofReal (D y) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hup
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hup
  have h2 := ENNReal.toReal_mono hne hlo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at h2
  have hL : 0 ≤ (μ U).toReal := ENNReal.toReal_nonneg
  have h3 : (c - ε) * (μ U).toReal ≤ max (c - ε) 0 * (μ U).toReal :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hL
  rw [abs_le]
  constructor <;> nlinarith
end GlobalTheory.CompanionTheory.SW.EulerDens
