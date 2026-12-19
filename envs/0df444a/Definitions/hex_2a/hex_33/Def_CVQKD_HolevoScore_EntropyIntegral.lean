-- Prove2me | Definitions.hex_2a.hex_33.Def_CVQKD_HolevoScore_EntropyIntegral
-- name    : CVQKD_HolevoScore_EntropyIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:49.538276+00:00
-- url     : https://prove2.me/theorems/2a335960-50b8-5e22-8b62-61f9fbc34aed
-- title:
--   CVQKD Gaussian definitions for HolevoScore / EntropyIntegral
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.EntropyIntegral` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact integral representation of the unchanged physical scalar Holevo function. All physical boundary inputs are included; endpoint logarithms are handled by Lebesgue integrability rather than by a faithful-input assumption. Specifically, it provides `corrSq`, `detA`, `detA_factor`, `detA_pos`, `detB`, `detB_factor`, `determinant`, `discriminant`, `discriminant_sq`, `holevoIntegrand`, and 14 further auxiliary declarations (24 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.EntropyIntegral` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/EntropyIntegral.lean#L15-L184

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_d7.hex_c0.Def_CVQKD_HolevoScore_Schur
import Definitions.hex_9f.hex_ad.Def_CVQKD_Holevo_Pilot_Domain
import Definitions.hex_89.hex_6e.Def_CVQKD_Holevo_Pilot_Entropy
import Definitions.hex_c6.hex_70.Def_CVQKD_Parallel_Probability_ConfidenceCore
import Definitions.hex_7f.hex_7f.Def_CVQKD_Parallel_Probability_ThermalEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact integral representation of the unchanged physical scalar Holevo
function. All physical boundary inputs are included; endpoint logarithms are
handled by Lebesgue integrability rather than by a faithful-input assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot

def corrSq (g : Fin 4 → ℝ) : ℝ := g 2 ^ 2 + g 3 ^ 2
def determinant (g : Fin 4 → ℝ) : ℝ := g 0 * g 1 - corrSq g
def discriminant (g : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((g 0 + g 1 - 1) ^ 2 - 4 * corrSq g)
def occupationFirst (g : Fin 4 → ℝ) : ℝ :=
  (discriminant g + g 0 - g 1 - 1) / 2
def occupationSecond (g : Fin 4 → ℝ) : ℝ :=
  (discriminant g - g 0 + g 1 - 1) / 2
def occupationConditional (g : Fin 4 → ℝ) : ℝ := determinant g / g 1 - 1
def detA (g : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  (g 0 - θ) * (g 1 - 1 + θ) - corrSq g
def detB (g : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  (g 0 - θ) * g 1 - corrSq g
def holevoIntegrand (g : Fin 4 → ℝ) (θ : ℝ) : ℝ :=
  Real.log (detA g θ) - Real.log (detB g θ)

theorem physical_determinant_bounds {g : Fin 4 → ℝ}
    (hg : g ∈ physicalParameters) : g 0 ≤ determinant g ∧ g 1 ≤ determinant g := by
  have h := (physical_iff_two_determinants g).mp hg
  dsimp [determinant, corrSq]
  constructor <;> nlinarith [h.2.2.1, h.2.2.2]

theorem discriminant_sq {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    discriminant g ^ 2 = (g 0 + g 1 - 1) ^ 2 - 4 * corrSq g := by
  apply Real.sq_sqrt
  have h := (physical_iff_two_determinants g).mp hg
  dsimp [corrSq]
  nlinarith [h.2.2.1, sq_nonneg (g 0 - g 1 - 1)]

theorem occupations_nonneg {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    0 ≤ occupationFirst g ∧ 0 ≤ occupationSecond g ∧
      0 ≤ occupationConditional g := by
  have hp := (physical_iff_two_determinants g).mp hg
  have h1 : (1 - g 0 + g 1) ^ 2 ≤ (g 0 + g 1 - 1) ^ 2 - 4 * corrSq g := by
    dsimp [corrSq]
    nlinarith [hp.2.2.1]
  have h2 : (1 + g 0 - g 1) ^ 2 ≤ (g 0 + g 1 - 1) ^ 2 - 4 * corrSq g := by
    dsimp [corrSq]
    nlinarith [hp.2.2.2]
  have hd1 := Real.sqrt_le_sqrt h1
  have hd2 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq_eq_abs] at hd1 hd2
  have hy : 0 < g 1 := by linarith [hg.2.1]
  have hQ := (physical_determinant_bounds hg).2
  refine ⟨?_, ?_, ?_⟩
  · dsimp [occupationFirst, discriminant]
    linarith [le_abs_self (1 - g 0 + g 1)]
  · dsimp [occupationSecond, discriminant]
    linarith [le_abs_self (1 + g 0 - g 1)]
  · dsimp [occupationConditional]
    exact sub_nonneg.mpr ((le_div_iff₀ hy).mpr (by simpa using hQ))

theorem detA_factor {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) (θ : ℝ) :
    detA g θ = (occupationFirst g + 1 - θ) * (occupationSecond g + θ) := by
  have h := discriminant_sq hg
  dsimp [detA, occupationFirst, occupationSecond]
  nlinarith

theorem detB_factor {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) (θ : ℝ) :
    detB g θ = g 1 * (occupationConditional g + 1 - θ) := by
  have hy : g 1 ≠ 0 := by linarith [hg.2.1]
  dsimp [detB, occupationConditional, determinant]
  field_simp
  ring

theorem detA_pos {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : 0 < detA g θ := by
  rw [detA_factor hg]
  have h := occupations_nonneg hg
  exact mul_pos (by linarith [h.1, hθ.2]) (by linarith [h.2.1, hθ.1])

theorem scalarD_eq_twice (g : Fin 4 → ℝ) : scalarD g = 2 * discriminant g := by
  unfold scalarD scalarA scalarB scalarZ discriminant corrSq
  rw [show ((2 * g 0 - 1) + (2 * g 1 - 1)) ^ 2 -
      4 * (4 * (g 2 ^ 2 + g 3 ^ 2)) =
      4 * ((g 0 + g 1 - 1) ^ 2 - 4 * (g 2 ^ 2 + g 3 ^ 2)) by ring]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- Literal agreement with the existing scalar definition, not a replacement
entropy convention. Its component correspondence is inherited by transitivity. -/
theorem scalarHolevo_eq_occupations {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarHolevo g =
      (bosonicEntropyNats (occupationFirst g) + bosonicEntropyNats (occupationSecond g) -
        bosonicEntropyNats (occupationConditional g)) / Real.log 2 := by
  rw [scalarHolevo_unsorted, covarianceHolevoBits, scalarD_eq_twice]
  have hy : g 1 ≠ 0 := by linarith [hg.2.1]
  congr 2
  · congr 1 <;> dsimp [scalarA, scalarB, occupationFirst, occupationSecond] <;> ring
  · congr 1
    dsimp [scalarConditional, scalarA, scalarB, scalarZ, occupationConditional, determinant, corrSq]
    field_simp
    ring

theorem integrableOn_log_add (N : ℝ) :
    IntegrableOn (fun θ : ℝ => Real.log (N + θ)) (Ioo 0 1) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
  simpa using (intervalIntegral.intervalIntegrable_log' (a := N) (b := N + 1)).comp_add_left N

theorem integrableOn_log_sub (N : ℝ) :
    IntegrableOn (fun θ : ℝ => Real.log (N + 1 - θ)) (Ioo 0 1) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
  simpa using (intervalIntegral.intervalIntegrable_log' (a := N + 1) (b := N)).comp_sub_left (N + 1)

theorem integral_log_add (N : ℝ) :
    (∫ θ in Ioo (0 : ℝ) 1, Real.log (N + θ)) = bosonicEntropyNats N - 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_left, integral_log]
  simp only [add_zero]
  dsimp [bosonicEntropyNats]
  ring

theorem integral_log_sub (N : ℝ) :
    (∫ θ in Ioo (0 : ℝ) 1, Real.log (N + 1 - θ)) = bosonicEntropyNats N - 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left, integral_log]
  simp only [add_sub_cancel_right, sub_zero]
  dsimp [bosonicEntropyNats]
  ring

theorem holevoIntegrand_eq_logs {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    holevoIntegrand g θ = Real.log (occupationFirst g + 1 - θ) +
      Real.log (occupationSecond g + θ) -
      (Real.log (g 1) + Real.log (occupationConditional g + 1 - θ)) := by
  have h := occupations_nonneg hg
  unfold holevoIntegrand
  rw [detA_factor hg, detB_factor hg,
    Real.log_mul (by linarith [h.1, hθ.2] : occupationFirst g + 1 - θ ≠ 0)
      (by linarith [h.2.1, hθ.1] : occupationSecond g + θ ≠ 0),
    Real.log_mul (by linarith [hg.2.1] : g 1 ≠ 0)
      (by linarith [h.2.2, hθ.2] : occupationConditional g + 1 - θ ≠ 0)]

theorem integrableOn_holevoIntegrand {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    IntegrableOn (holevoIntegrand g) (Ioo 0 1) := by
  have h := ((integrableOn_log_sub (occupationFirst g)).add
    (integrableOn_log_add (occupationSecond g))).sub
      ((integrableOn_const (C := Real.log (g 1)) (by simp)).add (integrableOn_log_sub (occupationConditional g)))
  apply h.congr
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
  exact (holevoIntegrand_eq_logs hg hθ).symm

/-- Exact full-physical-domain integral identity, including vacuum and all pure
boundaries. No strictly positive occupation is assumed for the input. -/
theorem scalarHolevo_integral {g : Fin 4 → ℝ} (hg : g ∈ physicalParameters) :
    scalarHolevo g = (1 + Real.log (g 1) +
      ∫ θ in Ioo (0 : ℝ) 1, holevoIntegrand g θ) / Real.log 2 := by
  have hconst : IntegrableOn (fun _ : ℝ => Real.log (g 1)) (Ioo 0 1) :=
    integrableOn_const (by simp)
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioo
    (fun θ hθ => holevoIntegrand_eq_logs hg hθ)
  have hsub := integral_sub
    ((integrableOn_log_sub (occupationFirst g)).add (integrableOn_log_add (occupationSecond g)))
    (hconst.add (integrableOn_log_sub (occupationConditional g)))
  have hadd1 := integral_add (integrableOn_log_sub (occupationFirst g))
    (integrableOn_log_add (occupationSecond g))
  have hadd2 := integral_add hconst (integrableOn_log_sub (occupationConditional g))
  simp only [Pi.add_apply] at hsub hadd1 hadd2
  rw [he, hsub, hadd1, hadd2, integral_log_sub, integral_log_add, integral_log_sub,
    setIntegral_const]
  norm_num [Measure.real, Real.volume_Ioo]
  rw [scalarHolevo_eq_occupations hg]
  congr 1
  ring

end CVQKD.HolevoScore


