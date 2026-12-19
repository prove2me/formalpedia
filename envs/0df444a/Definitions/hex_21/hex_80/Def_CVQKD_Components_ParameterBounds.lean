-- Prove2me | Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
-- name    : CVQKD_Components_ParameterBounds
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:26.5707+00:00
-- url     : https://prove2.me/theorems/218014ad-bd46-57ac-9c5d-809efbfdb9da
-- title:
--   CVQKD definitions for Components / ParameterBounds
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ParameterBounds` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact scalar physicality and finite-domain bounds for the fixed parameter expressions. Identification with actual moments or operator spectra is separate. Specifically, it provides `correlationAmplitude_sq_le`, `quantumA_one_le`, `quantumB_one_le`, `schurVariance_one_le`, `schurVariance_pos`, `spectralDiscriminant_lower`, `symplecticFirst_one_le`, `symplecticSecond_one_le` (8 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ParameterBounds` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ParameterBounds.lean#L14-L82

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions

/-! Exact scalar physicality and finite-domain bounds for the fixed parameter
expressions. Identification with actual moments or operator spectra is separate. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
open Matrix
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Resolution CVQKD.Operator

theorem quantumA_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 1 ≤ quantumA Λ := by
  have h := aliceVariance_one_le Λ hΛ
  unfold quantumA
  linarith

theorem quantumB_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : 1 ≤ quantumB Λ := by
  have h := bobVariance_one_le Λ hΛ
  unfold quantumB
  linarith

/-- The two exact correlation bounds give the full scalar physicality inequality. -/
theorem correlationAmplitude_sq_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    correlationAmplitude Λ ^ 2 ≤
      quantumA Λ * quantumB Λ - 1 - |quantumA Λ - quantumB Λ| := by
  by_cases h : quantumA Λ ≤ quantumB Λ
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hc := recordedCorrelation_sq_le_alice_excess Λ hΛ
    unfold quantumA quantumB correlationAmplitude
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    have hc := recordedCorrelation_sq_le_bob_excess Λ hΛ
    unfold quantumA quantumB correlationAmplitude
    nlinarith

/-- A quantitative lower bound for the fixed square-root expression. -/
theorem spectralDiscriminant_lower (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    2 + |quantumA Λ - quantumB Λ| ≤ spectralDiscriminant Λ := by
  have hc := correlationAmplitude_sq_le Λ hΛ
  have hs := sq_abs (quantumA Λ - quantumB Λ)
  have hr : (2 + |quantumA Λ - quantumB Λ|) ^ 2 ≤
      (quantumA Λ + quantumB Λ) ^ 2 - 4 * correlationAmplitude Λ ^ 2 := by
    nlinarith
  have h := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq (by positivity)] at h
  exact h

theorem symplecticFirst_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ symplecticFirst Λ := by
  have h := spectralDiscriminant_lower Λ hΛ
  have ha := neg_le_abs (quantumA Λ - quantumB Λ)
  unfold symplecticFirst
  linarith

theorem symplecticSecond_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ symplecticSecond Λ := by
  have h := spectralDiscriminant_lower Λ hΛ
  have ha := le_abs_self (quantumA Λ - quantumB Λ)
  unfold symplecticSecond
  linarith

/-- The actual fixed Schur expression stays at least one, without dividing by
its excess or requiring a nonzero correlation. -/
theorem schurVariance_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ := by
  have hb : 0 < bobVariance Λ := lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)
  have hc := (div_le_iff₀ hb).mpr (recordedCorrelation_sq_le_alice_excess Λ hΛ)
  linarith

theorem schurVariance_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    0 < aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ :=
  lt_of_lt_of_le zero_lt_one (schurVariance_one_le Λ hΛ)

end CVQKD.Components


