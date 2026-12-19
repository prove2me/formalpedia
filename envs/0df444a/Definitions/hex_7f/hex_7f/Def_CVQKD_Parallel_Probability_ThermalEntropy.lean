-- Prove2me | Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
-- name    : CVQKD_Parallel_Probability_ThermalEntropy
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:43.513135+00:00
-- url     : https://prove2.me/theorems/7f7fc5cf-28b1-5e57-9e37-0d27c0785903
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / ThermalEntropy
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.ThermalEntropy` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Scalar thermal probability and entropy. All sampled indices belong to the strictly positive support. No operator entropy or spectral assertion occurs. Specifically, it provides `ThermalSupport`, `bosonicEntropyNats`, `bosonicEntropyNats_zero`, `componentCovarianceHolevoBits`, `component_thermalEntropy_difference`, `component_thermalEntropy_difference_schur`, `covarianceHolevoBits`, `covarianceHolevoBits_sorted`, `covarianceHolevoBits_swap`, `thermalEntropy`, and 13 further auxiliary declarations (23 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.ThermalEntropy` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/ThermalEntropy.lean#L14-L225

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_5f.hex_b8.Def_CVQKD_Components_ParameterBounds_GaussExt
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_a2.hex_68.Def_CVQKD_Components_Parameters_GaussExt
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Scalar thermal probability and entropy. All sampled indices belong to the
strictly positive support. No operator entropy or spectral assertion occurs. -/
noncomputable section
namespace CVQKD.Parallel.Probability
open scoped BigOperators
open CVQKD.Components

/-- The occupied scalar support; zero-weight indices are not sampled. -/
def ThermalSupport (r : ℝ) := {k : ℕ // 0 < thermalWeight r k}

/-- Natural-log surprisal, defined only on the strictly positive support. -/
def thermalSurprisal (r : ℝ) (k : ThermalSupport r) : ℝ :=
  -Real.log (thermalWeight r k.val)

/-- Entropy expression in nats, with its literal zero-ratio value. -/
def thermalEntropy (r : ℝ) : ℝ :=
  -Real.log (1 - r) - r * Real.log r / (1 - r)

@[simp] theorem thermalEntropy_zero : thermalEntropy 0 = 0 := by
  simp [thermalEntropy]

theorem thermalEntropy_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ thermalEntropy r := by
  have hfirst : Real.log (1 - r) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr hr1.le) (by linarith)
  have hsecond : r * Real.log r / (1 - r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hr0 (Real.log_nonpos hr0 hr1.le))
      (sub_nonneg.mpr hr1.le)
  dsimp [thermalEntropy]
  linarith

@[simp] theorem thermalWeight_zero_ratio (k : ℕ) :
    thermalWeight 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [thermalWeight]

theorem thermalSupport_vacuum (k : ThermalSupport 0) : k.val = 0 := by
  by_contra hk
  have h := k.property
  simp [thermalWeight_zero_ratio, hk] at h

@[simp] theorem thermalSurprisal_vacuum (k : ThermalSupport 0) :
    thermalSurprisal 0 k = 0 := by
  simp [thermalSurprisal, thermalSupport_vacuum k, thermalWeight]

theorem thermalWeight_support_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ThermalSupport r => thermalWeight r k.val) 1 := by
  apply (hasSum_subtype_iff_of_support_subset ?_).mpr (thermalWeight_hasSum hr0 hr1)
  intro k hk
  exact lt_of_le_of_ne (thermalWeight_nonneg hr0 hr1 k) (Ne.symm hk)

/-- The manuscript bosonic entropy expression, in nats. -/
def bosonicEntropyNats (N : ℝ) : ℝ :=
  (N + 1) * Real.log (N + 1) - N * Real.log N

@[simp] theorem bosonicEntropyNats_zero : bosonicEntropyNats 0 = 0 := by
  simp [bosonicEntropyNats]

/-- Purely scalar identity; this does not identify any operator entropy. -/
theorem thermalEntropy_eq_bosonic {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    thermalEntropy r = bosonicEntropyNats (r / (1 - r)) := by
  rcases eq_or_lt_of_le hr0 with hr | hr
  · subst r
    simp
  · have hd : 0 < 1 - r := sub_pos.mpr hr1
    have hplus : r / (1 - r) + 1 = 1 / (1 - r) := by field_simp; ring
    simp only [thermalEntropy, bosonicEntropyNats, hplus,
      Real.log_div hr.ne' hd.ne', Real.log_div one_ne_zero hd.ne', Real.log_one]
    field_simp; ring

theorem thermalRatio_mem_unit {ν : ℝ} (hν : 1 ≤ ν) :
    0 ≤ thermalRatio ν ∧ thermalRatio ν < 1 := by
  have hd : 0 < ν + 1 := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hν) hd.le
  · exact (div_lt_one hd).mpr (by linarith)

/-- Exact covariance-parameter entropy expression, including ν = 1. -/
theorem thermalEntropy_thermalRatio {ν : ℝ} (hν : 1 ≤ ν) :
    thermalEntropy (thermalRatio ν) = bosonicEntropyNats ((ν - 1) / 2) := by
  have hr := thermalRatio_mem_unit hν
  rw [thermalEntropy_eq_bosonic hr.1 hr.2]
  congr 1
  dsimp [thermalRatio]
  have hd : ν + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Scalar entropy difference in bits; no actual quantum entropy is asserted. -/
def covarianceHolevoBits (ν₁ ν₂ νc : ℝ) : ℝ :=
  (bosonicEntropyNats ((ν₁ - 1) / 2) + bosonicEntropyNats ((ν₂ - 1) / 2) -
    bosonicEntropyNats ((νc - 1) / 2)) / Real.log 2

theorem thermalEntropy_difference_eq_covarianceHolevo {ν₁ ν₂ νc : ℝ}
    (h₁ : 1 ≤ ν₁) (h₂ : 1 ≤ ν₂) (hc : 1 ≤ νc) :
    (thermalEntropy (thermalRatio ν₁) + thermalEntropy (thermalRatio ν₂) -
      thermalEntropy (thermalRatio νc)) / Real.log 2 =
      covarianceHolevoBits ν₁ ν₂ νc := by
  rw [thermalEntropy_thermalRatio h₁, thermalEntropy_thermalRatio h₂,
    thermalEntropy_thermalRatio hc]
  rfl

theorem covarianceHolevoBits_swap (ν₁ ν₂ νc : ℝ) :
    covarianceHolevoBits ν₁ ν₂ νc = covarianceHolevoBits ν₂ ν₁ νc := by
  simp only [covarianceHolevoBits, add_comm]

/-- The unsorted covariance pair agrees with the manuscript's sorted pair.
The sign split merely exchanges the two scalar factors. -/
theorem covarianceHolevoBits_sorted (D a b νc : ℝ) :
    covarianceHolevoBits ((D + a - b) / 2) ((D - a + b) / 2) νc =
      covarianceHolevoBits ((D + |a - b|) / 2) ((D - |a - b|) / 2) νc := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    congr 1 <;> ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), covarianceHolevoBits_swap]
    congr 1 <;> ring

/-- The literal manuscript covariance Holevo scalar in bits. This definition
has no operator-entropy interpretation in this probability package. -/
def componentCovarianceHolevoBits (Λ : CVQKD.Fock.ParameterMatrix) : ℝ :=
  covarianceHolevoBits
    ((spectralDiscriminant Λ + |quantumA Λ - quantumB Λ|) / 2)
    ((spectralDiscriminant Λ - |quantumA Λ - quantumB Λ|) / 2)
    (symplecticConditional Λ)

/-- Exact scalar entropy-expression agreement for existing covariance ratios,
including zero ratios and either ordering of the two scalar eigenparameters. -/
theorem component_thermalEntropy_difference (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    (thermalEntropy (thermalRatio (symplecticFirst Λ)) +
      thermalEntropy (thermalRatio (symplecticSecond Λ)) -
      thermalEntropy (thermalRatio (symplecticConditional Λ))) / Real.log 2 =
      componentCovarianceHolevoBits Λ := by
  rw [thermalEntropy_difference_eq_covarianceHolevo
    (symplecticFirst_one_le Λ hΛ) (symplecticSecond_one_le Λ hΛ)
    (symplecticConditional_one_le Λ hΛ)]
  exact covarianceHolevoBits_sorted _ _ _ _

/-- The covariance and conditional-Schur conventions give the same scalar ratio. -/
theorem thermalRatio_twice_sub_one {v : ℝ} (hv : v ≠ 0) :
    thermalRatio (2 * v - 1) = 1 - 1 / v := by
  dsimp [thermalRatio]
  field_simp
  ring

/-- The existing conditional covariance expression equals the ratio used by
`conditionalRatio`; this is scalar algebra, independent of its operator proof. -/
theorem thermalRatio_symplecticConditional_eq_schur (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    thermalRatio (symplecticConditional Λ) = 1 - 1 / schurVariance Λ := by
  rw [symplecticConditional_eq_schur]
  exact thermalRatio_twice_sub_one (schurVariance_pos Λ hΛ).ne'

/-- Scalar Holevo agreement in the exact Schur-ratio convention of the original
one-copy conditional thermal weights. -/
theorem component_thermalEntropy_difference_schur (Λ : CVQKD.Fock.ParameterMatrix)
    (hΛ : Λ ∈ CVQKD.Resolution.matrixBall) :
    (thermalEntropy (thermalRatio (symplecticFirst Λ)) +
      thermalEntropy (thermalRatio (symplecticSecond Λ)) -
      thermalEntropy (1 - 1 / schurVariance Λ)) / Real.log 2 =
      componentCovarianceHolevoBits Λ := by
  rw [← thermalRatio_symplecticConditional_eq_schur Λ hΛ]
  exact component_thermalEntropy_difference Λ hΛ

end CVQKD.Parallel.Probability


