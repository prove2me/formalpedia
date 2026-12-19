-- Prove2me | Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
-- name    : CVQKD_Components_SqueezingParameters
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:11.053388+00:00
-- url     : https://prove2.me/theorems/a1c9d90f-e685-5383-a599-10136ca83e8a
-- title:
--   CVQKD definitions for Components / SqueezingParameters
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.SqueezingParameters` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact algebra for the prescribed, unsorted symplectic parameters. No division by correlation, squeezing, a thermal ratio or a spectral gap. Specifically, it provides `covarianceDeterminant`, `covarianceDeterminant_sub_alice`, `covarianceDeterminant_sub_bob`, `one_sub_unconditionalSqueezing_sq`, `spectralDiscriminant_pos`, `spectralDiscriminant_sq`, `squeezingDenominator`, `squeezingDenominator_pos`, `symplecticFirst_add_second`, `symplecticFirst_mul_second`, and 17 further auxiliary declarations (27 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.SqueezingParameters` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezingParameters.lean#L12-L259

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock

def unconditionalFirstRatio (Λ : ParameterMatrix) : ℝ := thermalRatio (symplecticFirst Λ)
def unconditionalSecondRatio (Λ : ParameterMatrix) : ℝ := thermalRatio (symplecticSecond Λ)
def squeezingDenominator (Λ : ParameterMatrix) : ℝ :=
  quantumA Λ + quantumB Λ + spectralDiscriminant Λ
def unconditionalSqueezing (Λ : ParameterMatrix) : ℂ :=
  4 * conj (recordedCorrelation Λ) / (squeezingDenominator Λ : ℂ)
def covarianceDeterminant (Λ : ParameterMatrix) : ℝ :=
  aliceVariance Λ * bobVariance Λ - ‖recordedCorrelation Λ‖ ^ 2
def thermalParameterProduct (Λ : ParameterMatrix) : ℝ :=
  (symplecticFirst Λ + 1) * (symplecticSecond Λ + 1)

theorem unconditionalFirstRatio_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 ≤ unconditionalFirstRatio Λ := by
  have h := symplecticFirst_one_le Λ hΛ
  exact div_nonneg (by linarith) (by linarith)

theorem unconditionalFirstRatio_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : unconditionalFirstRatio Λ < 1 := by
  have h := symplecticFirst_one_le Λ hΛ
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem unconditionalSecondRatio_nonneg (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 ≤ unconditionalSecondRatio Λ := by
  have h := symplecticSecond_one_le Λ hΛ
  exact div_nonneg (by linarith) (by linarith)

theorem unconditionalSecondRatio_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : unconditionalSecondRatio Λ < 1 := by
  have h := symplecticSecond_one_le Λ hΛ
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem spectralDiscriminant_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < spectralDiscriminant Λ := by
  have h := spectralDiscriminant_lower Λ hΛ
  linarith [abs_nonneg (quantumA Λ - quantumB Λ)]

theorem spectralDiscriminant_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    spectralDiscriminant Λ ^ 2 =
      (quantumA Λ + quantumB Λ) ^ 2 - 16 * ‖recordedCorrelation Λ‖ ^ 2 := by
  have hc := correlationAmplitude_sq_le Λ hΛ
  have hnon : 0 ≤ (quantumA Λ + quantumB Λ) ^ 2 - 4 * correlationAmplitude Λ ^ 2 := by
    nlinarith [sq_nonneg (quantumA Λ - quantumB Λ), abs_nonneg (quantumA Λ - quantumB Λ)]
  rw [spectralDiscriminant, Real.sq_sqrt hnon]
  unfold correlationAmplitude
  ring

theorem squeezingDenominator_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < squeezingDenominator Λ := by
  have ha := quantumA_one_le Λ hΛ
  have hb := quantumB_one_le Λ hΛ
  have hd := spectralDiscriminant_pos Λ hΛ
  unfold squeezingDenominator
  linarith

theorem unconditionalSqueezing_norm_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ‖unconditionalSqueezing Λ‖ ^ 2 =
      (quantumA Λ + quantumB Λ - spectralDiscriminant Λ) / squeezingDenominator Λ := by
  have ht := (squeezingDenominator_pos Λ hΛ).ne'
  have hd := spectralDiscriminant_sq Λ hΛ
  unfold unconditionalSqueezing
  norm_num only [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  field_simp [ht]
  unfold squeezingDenominator
  nlinarith

theorem unconditionalSqueezing_norm_lt_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : ‖unconditionalSqueezing Λ‖ < 1 := by
  have ht := squeezingDenominator_pos Λ hΛ
  have hd := spectralDiscriminant_pos Λ hΛ
  have hsq : ‖unconditionalSqueezing Λ‖ ^ 2 < 1 := by
    rw [unconditionalSqueezing_norm_sq Λ hΛ]
    apply (div_lt_one ht).mpr
    unfold squeezingDenominator
    linarith
  nlinarith [norm_nonneg (unconditionalSqueezing Λ)]

theorem symplecticFirst_add_second (Λ : ParameterMatrix) :
    symplecticFirst Λ + symplecticSecond Λ = spectralDiscriminant Λ := by
  unfold symplecticFirst symplecticSecond
  ring

theorem symplecticFirst_sub_second (Λ : ParameterMatrix) :
    symplecticFirst Λ - symplecticSecond Λ = quantumA Λ - quantumB Λ := by
  unfold symplecticFirst symplecticSecond
  ring

theorem symplecticFirst_mul_second (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    symplecticFirst Λ * symplecticSecond Λ =
      quantumA Λ * quantumB Λ - 4 * ‖recordedCorrelation Λ‖ ^ 2 := by
  have h := spectralDiscriminant_sq Λ hΛ
  unfold symplecticFirst symplecticSecond
  nlinarith

theorem thermalParameterProduct_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 0 < thermalParameterProduct Λ := by
  have h₁ := symplecticFirst_one_le Λ hΛ
  have h₂ := symplecticSecond_one_le Λ hΛ
  exact mul_pos (by linarith) (by linarith)

theorem covarianceDeterminant_sub_bob (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    4 * (covarianceDeterminant Λ - bobVariance Λ) =
      (symplecticFirst Λ - 1) * (symplecticSecond Λ + 1) := by
  have hp := symplecticFirst_mul_second Λ hΛ
  have hs := symplecticFirst_sub_second Λ
  unfold covarianceDeterminant quantumA quantumB at *
  nlinarith

theorem covarianceDeterminant_sub_alice (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    4 * (covarianceDeterminant Λ - aliceVariance Λ) =
      (symplecticSecond Λ - 1) * (symplecticFirst Λ + 1) := by
  have hp := symplecticFirst_mul_second Λ hΛ
  have hs := symplecticFirst_sub_second Λ
  unfold covarianceDeterminant quantumA quantumB at *
  nlinarith

theorem one_sub_unconditionalSqueezing_sq (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 - ‖unconditionalSqueezing Λ‖ ^ 2 =
      2 * spectralDiscriminant Λ / squeezingDenominator Λ := by
  rw [unconditionalSqueezing_norm_sq Λ hΛ]
  field_simp [(squeezingDenominator_pos Λ hΛ).ne']
  unfold squeezingDenominator
  ring

theorem unconditionalSqueezing_gap_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < 1 - ‖unconditionalSqueezing Λ‖ ^ 2 := by
  rw [one_sub_unconditionalSqueezing_sq Λ hΛ]
  exact div_pos (mul_pos (by norm_num) (spectralDiscriminant_pos Λ hΛ))
    (squeezingDenominator_pos Λ hΛ)

theorem thermalFirstRatio_parameterProduct (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    unconditionalFirstRatio Λ * thermalParameterProduct Λ =
      4 * (covarianceDeterminant Λ - bobVariance Λ) := by
  rw [covarianceDeterminant_sub_bob Λ hΛ]
  unfold unconditionalFirstRatio thermalRatio thermalParameterProduct
  field_simp [show symplecticFirst Λ + 1 ≠ 0 by linarith [symplecticFirst_one_le Λ hΛ]]

theorem thermalSecondRatio_parameterProduct (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    unconditionalSecondRatio Λ * thermalParameterProduct Λ =
      4 * (covarianceDeterminant Λ - aliceVariance Λ) := by
  rw [covarianceDeterminant_sub_alice Λ hΛ]
  unfold unconditionalSecondRatio thermalRatio thermalParameterProduct
  field_simp [show symplecticSecond Λ + 1 ≠ 0 by linarith [symplecticSecond_one_le Λ hΛ]]

theorem unconditional_thermalGap_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
      (unconditionalSqueezing Λ) :=
  squeezedThermalGap_pos (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ)
    (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ)
    (unconditionalSqueezing_norm_lt_one Λ hΛ)

theorem unconditionalSqueezing_discriminant (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    unconditionalSqueezing Λ * (spectralDiscriminant Λ : ℂ) =
      2 * conj (recordedCorrelation Λ) * ((1 - ‖unconditionalSqueezing Λ‖ ^ 2 : ℝ) : ℂ) := by
  rw [one_sub_unconditionalSqueezing_sq Λ hΛ, unconditionalSqueezing]
  push_cast
  ring

end CVQKD.Components


