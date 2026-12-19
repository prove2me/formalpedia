-- Prove2me | Definitions.hex_6e.hex_44.Def_CVQKD_Integration_ThermalLosses
-- name    : CVQKD_Integration_ThermalLosses
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:18:09.118065+00:00
-- url     : https://prove2.me/theorems/6e44a1b8-374e-5c24-9e49-4d048fc61128
-- title:
--   CVQKD Gaussian definitions for Integration / ThermalLosses
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Integration.ThermalLosses` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual finite-copy operator filter losses at the original natural-log thermal thresholds. All occupation indices and vacuum factors are retained. Specifically, it provides `actualLowerThreshold`, `actualThermalRatios`, `actualThermalRatios_lt_one`, `actualThermalRatios_nonneg`, `actual_eve_lower_filterLoss_le`, `actual_unconditional_event_summable`, `actual_unconditional_small_weight_sum`, `actual_unconditional_weight_reindex`, `pairedOccupationEquiv` (9 declarations in total).
--
--   Mathematically, these definitions belong to the full-record optical/classical witness integration and measurability bridges layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Integration.ThermalLosses` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Integration/ThermalLosses.lean#L12-L93

import Definitions.hex_75.hex_89.Def_CVQKD_Components_ActualClippingLosses
import Definitions.hex_4a.hex_01.Def_CVQKD_Components_ClippingOperators
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_75.hex_18.Def_CVQKD_Integration_ClippingLossBridge
import Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
import Definitions.hex_08.hex_d5.Def_CVQKD_Parallel_Probability_ThermalClippingWeights
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Definitions.hex_4a.hex_b6.Def_CVQKD_Parallel_Probability_ThermalProduct
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! Actual finite-copy operator filter losses at the original natural-log
thermal thresholds. All occupation indices and vacuum factors are retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Integration
open CVQKD.Components CVQKD.Parallel.Probability CVQKD.Parallel.ClippingAssembly
open CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Heterodyne

/-- Only a relabelling of all two-mode occupation indices. -/
def pairedOccupationEquiv (n : ℕ) : (Fin n → ℕ × ℕ) ≃ (Fin n × Fin 2 → ℕ) where
  toFun k i := ![(k i.1).1, (k i.1).2] i.2
  invFun k i := (k (i,0), k (i,1))
  left_inv k := by funext i; simp
  right_inv k := by
    funext i
    rcases i with ⟨i,j⟩
    fin_cases j <;> simp

/-- Scalar ratios taken from the actual marginal covariance. -/
def actualThermalRatios (Λ : ParameterMatrix) : Fin 2 → ℝ :=
  ![unconditionalFirstRatio Λ, unconditionalSecondRatio Λ]

theorem actualThermalRatios_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ∀ j, 0 ≤ actualThermalRatios Λ j := by
  intro j
  fin_cases j
  · exact unconditionalFirstRatio_nonneg Λ hΛ
  · exact unconditionalSecondRatio_nonneg Λ hΛ

theorem actualThermalRatios_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ∀ j, actualThermalRatios Λ j < 1 := by
  intro j
  fin_cases j
  · exact unconditionalFirstRatio_lt_one Λ hΛ
  · exact unconditionalSecondRatio_lt_one Λ hΛ

theorem actual_unconditional_weight_reindex (n : ℕ) (Λ : ParameterMatrix)
    (k : Fin n → ℕ × ℕ) :
    thermalRawProductWeight (repeatedThermalRatios n (actualThermalRatios Λ))
      (pairedOccupationEquiv n k) = finiteUnconditionalWeight n Λ k := by
  simp only [thermalRawProductWeight, Fintype.prod_prod_type, repeatedThermalRatios,
    Fin.prod_univ_two, actualThermalRatios, pairedOccupationEquiv, Equiv.coe_fn_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    finiteUnconditionalWeight, unconditionalWeight, twoModeThermalWeight_eq]

/-- The original lower threshold, before conversion of natural entropy to bits. -/
def actualLowerThreshold (n : ℕ) (Λ : ParameterMatrix) (t : ℝ) : ℝ :=
  Real.exp (-n * (∑ j, thermalEntropy (actualThermalRatios Λ j)) -
    2 * Real.sqrt (n*t) - t)

theorem actual_unconditional_small_weight_sum (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    (∑' k, if finiteUnconditionalWeight n Λ k < actualLowerThreshold n Λ t
      then finiteUnconditionalWeight n Λ k else 0) ≤ Real.exp (-t) := by
  have h := thermal_two_factor_small_weight_sum hn (actualThermalRatios Λ)
    (actualThermalRatios_nonneg Λ hΛ) (actualThermalRatios_lt_one Λ hΛ) ht
  have he := (pairedOccupationEquiv n).tsum_eq (fun k =>
    if thermalRawProductWeight (repeatedThermalRatios n (actualThermalRatios Λ)) k <
      actualLowerThreshold n Λ t then
      thermalRawProductWeight (repeatedThermalRatios n (actualThermalRatios Λ)) k else 0)
  simp only [actual_unconditional_weight_reindex] at he
  rw [he]
  exact h

theorem actual_unconditional_event_summable (n : ℕ)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (α : ℝ) :
    Summable (fun k => if finiteUnconditionalWeight n Λ k < α
      then finiteUnconditionalWeight n Λ k else 0) := by
  have hs := thermalRawProduct_event_summable
    (repeatedThermalRatios n (actualThermalRatios Λ))
    (fun i => actualThermalRatios_nonneg Λ hΛ i.2)
    (fun i => actualThermalRatios_lt_one Λ hΛ i.2) (fun w => w < α)
  have he := (pairedOccupationEquiv n).summable_iff.mpr hs
  simpa only [Function.comp_def, actual_unconditional_weight_reindex] using he

theorem actual_eve_lower_filterLoss_le (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    {t : ℝ} (ht : 0 < t) :
    filterLoss (lowerClipFilter (actualLowerThreshold n Λ t) (eveMarginal n Λ))
      (eveMarginal n Λ) ≤ Real.exp (-t) := by
  exact (lower_filterLoss_le_tail (eveMarginal_positive n hn Λ hΛ)
    (finiteUnconditionalWeight n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ)
    (eveMarginal_clippingLosses n hn Λ hΛ) (Real.exp_pos _)
    (actual_unconditional_event_summable n Λ hΛ _)).trans
      (actual_unconditional_small_weight_sum n hn Λ hΛ ht)

end CVQKD.Integration


