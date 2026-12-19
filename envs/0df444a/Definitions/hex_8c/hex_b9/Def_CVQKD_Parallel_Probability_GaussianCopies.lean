-- Prove2me | Definitions.hex_8c.hex_b9.Def_CVQKD_Parallel_Probability_GaussianCopies
-- name    : CVQKD_Parallel_Probability_GaussianCopies
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:42.373367+00:00
-- url     : https://prove2.me/theorems/8cb99752-78e4-50f9-9ac5-29621fbda4fb
-- title:
--   CVQKD Gaussian definitions for Parallel / Probability / GaussianCopies
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Probability.GaussianCopies` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Exact finite-copy exponential moments. The products and their independence are consequences of ordinary complex volume and the original density formula. Specifically, it provides `classicalBobMGF`, `classicalLinearMGF`, `gaussianConditionalCoefficient`, `gaussianLinearVariance`, `gaussianLinearVariance_pos`, `gaussianRecordShear`, `gaussianRecordShear_measurePreserving`, `independentVariance_eq_gaussianLinearVariance`, `integrable_classicalBobMGF`, `integrable_classicalLinearMGF`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Probability.GaussianCopies` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Probability/GaussianCopies.lean#L15-L251

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_1d.hex_86.Def_CVQKD_Components_ClassicalLaw
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b9.hex_10.Def_CVQKD_Parallel_Probability_GaussianMGF
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.MeasureTheory.Group.Prod

/-! Exact finite-copy exponential moments. The products and their independence
are consequences of ordinary complex volume and the original density formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Parallel.Probability
open CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

 def recordCoordinates (n : ℕ) : Records n ≃ᵐ (Fin n → ℂ × ℂ) :=
  ((MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.prodCongr
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm

 theorem recordCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (recordCoordinates n) (recordMeasure n) volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Fin n)).symm.comp
    ((complex_volume_preserving_ofLp (Fin n)).prod
      (complex_volume_preserving_ofLp (Fin n)))

/-- Exponential weight of the finite-copy product density. -/
def vectorPairMGF (n : ℕ) (s r : ℝ) (b : ℂ) (t : ℝ) (z : Records n) : ℝ :=
  Real.exp (t * ‖z.1 + b • z.2‖ ^ 2) * gaussianDensity n s z.1 *
    gaussianDensity n r z.2

 theorem vectorPairMGF_eq_prod (n : ℕ) (s r : ℝ) (b : ℂ) (t : ℝ)
    (z : Records n) : vectorPairMGF n s r b t z =
      ∏ i : Fin n, scalarPairMGF s r b t (z.1 i) (z.2 i) := by
  simp only [vectorPairMGF, gaussianDensity_eq_prod, PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, scalarPairMGF,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Integrability for all actual copy counts, without an independence hypothesis. -/
theorem integrable_vectorPairMGF (n : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) :
    Integrable (vectorPairMGF n s r b t) (recordMeasure n) := by
  have hi : Integrable (fun p : Fin n → ℂ × ℂ =>
      ∏ i : Fin n, scalarPairMGF s r b t (p i).1 (p i).2) :=
    Integrable.fintype_prod (fun _ => integrable_scalarPairMGF hs hr b ht)
  have hi' := (recordCoordinates_measurePreserving n).integrable_comp_of_integrable hi
  apply hi'.congr
  filter_upwards with z
  exact (vectorPairMGF_eq_prod n s r b t z).symm

/-- The exact product MGF has exponent equal to the literal number of copies. -/
theorem integral_vectorPairMGF (n : ℕ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (b : ℂ) {t : ℝ} (ht : t * independentVariance s r b < 1) :
    (∫ z : Records n, vectorPairMGF n s r b t z ∂recordMeasure n) =
      ((1 - t * independentVariance s r b)⁻¹) ^ n := by
  simp_rw [vectorPairMGF_eq_prod]
  have he := (recordCoordinates_measurePreserving n).integral_comp
    (recordCoordinates n).measurableEmbedding
    (fun p : Fin n → ℂ × ℂ => ∏ i : Fin n, scalarPairMGF s r b t (p i).1 (p i).2)
  change (∫ z : Records n, ∏ i : Fin n, scalarPairMGF s r b t (z.1 i) (z.2 i)
      ∂recordMeasure n) = _ at he
  rw [he, integral_fintype_prod_volume_eq_prod
    (fun (_ : Fin n) (p : ℂ × ℂ) => scalarPairMGF s r b t p.1 p.2)]
  simp_rw [integral_scalarPairMGF hs hr b ht]
  simp

/-- The original density's triangular coefficient, in the fixed recorded convention. -/
def gaussianConditionalCoefficient (Λ : ParameterMatrix) : ℂ :=
  conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)

/-- Volume preserving addition of the original conditional mean. -/
def gaussianRecordShear (n : ℕ) (k : ℂ) : Records n ≃ᵐ Records n where
  toFun z := (z.1 + k • z.2, z.2)
  invFun z := (z.1 - k • z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable (fun z : Records n => (z.1 + k • z.2, z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Records n => (z.1 - k • z.2, z.2))
    fun_prop

theorem gaussianRecordShear_measurePreserving (n : ℕ) (k : ℂ) :
    MeasurePreserving (gaussianRecordShear n k) (recordMeasure n) (recordMeasure n) := by
  have hp : MeasurePreserving (fun z : Records n => (z.1, z.2 + k • z.1))
      (recordMeasure n) (recordMeasure n) :=
    (MeasurePreserving.id (volume : Measure (Outcome n))).skew_product
      (g := fun x y : Outcome n => y + k • x) (by fun_prop)
      (Filter.Eventually.of_forall (fun y => (measurePreserving_add_right volume (k • y)).map_eq))
  have hswap : MeasurePreserving (Prod.swap : Records n → Records n)
      (recordMeasure n) (recordMeasure n) := Measure.measurePreserving_swap
  exact hswap.comp (hp.comp hswap)

/-- Actual linear-record exponential weight, using the proved classical density. -/
def classicalLinearMGF (n : ℕ) (Λ : ParameterMatrix) (b : ℂ) (t : ℝ)
    (z : Records n) : ℝ :=
  Real.exp (t * ‖z.1 + b • z.2‖ ^ 2) * classicalDensity n Λ z

 theorem classicalLinearMGF_shear (n : ℕ) (Λ : ParameterMatrix) (b : ℂ)
    (t : ℝ) (z : Records n) :
    classicalLinearMGF n Λ b t (gaussianRecordShear n (gaussianConditionalCoefficient Λ) z) =
      vectorPairMGF n (schurVariance Λ) (bobVariance Λ)
        (gaussianConditionalCoefficient Λ + b) t z := by
  simp only [classicalLinearMGF, gaussianRecordShear, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, classicalDensity, gaussianConditionalCoefficient,
    add_sub_cancel_right, vectorPairMGF, add_smul, ← add_assoc]
  ring

/-- Exact MGF for every `X + b Y` in the actual comparison-component density. -/
theorem integral_classicalLinearMGF_schur (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) {t : ℝ}
    (ht : t * independentVariance (schurVariance Λ) (bobVariance Λ)
      (gaussianConditionalCoefficient Λ + b) < 1) :
    (∫ z : Records n, classicalLinearMGF n Λ b t z ∂recordMeasure n) =
      ((1 - t * independentVariance (schurVariance Λ) (bobVariance Λ)
        (gaussianConditionalCoefficient Λ + b))⁻¹) ^ n := by
  rw [← (gaussianRecordShear_measurePreserving n (gaussianConditionalCoefficient Λ)).integral_comp
    (gaussianRecordShear n (gaussianConditionalCoefficient Λ)).measurableEmbedding]
  simp_rw [classicalLinearMGF_shear]
  exact integral_vectorPairMGF n (schurVariance_pos Λ hΛ)
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) _ ht

theorem integrable_classicalLinearMGF_schur (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) {t : ℝ}
    (ht : t * independentVariance (schurVariance Λ) (bobVariance Λ)
      (gaussianConditionalCoefficient Λ + b) < 1) :
    Integrable (classicalLinearMGF n Λ b t) (recordMeasure n) := by
  apply ((gaussianRecordShear_measurePreserving n (gaussianConditionalCoefficient Λ)).integrable_comp_emb
    (gaussianRecordShear n (gaussianConditionalCoefficient Λ)).measurableEmbedding).mp
  have hi := integrable_vectorPairMGF n (schurVariance_pos Λ hΛ)
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) _ ht
  apply hi.congr
  filter_upwards with z
  exact (classicalLinearMGF_shear n Λ b t z).symm

/-- Variance of `X + b Y` in the fixed `E[conj X * Y]` convention. -/
def gaussianLinearVariance (Λ : ParameterMatrix) (b : ℂ) : ℝ :=
  aliceVariance Λ + ‖b‖ ^ 2 * bobVariance Λ + 2 * (b * recordedCorrelation Λ).re

/-- Schur and recorded covariance expressions agree exactly, including the
sign of the imaginary correlation for `b = I`. -/
theorem independentVariance_eq_gaussianLinearVariance (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) :
    independentVariance (schurVariance Λ) (bobVariance Λ)
      (gaussianConditionalCoefficient Λ + b) = gaussianLinearVariance Λ b := by
  have hb : bobVariance Λ ≠ 0 := ne_of_gt
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ))
  simp only [independentVariance, schurVariance, gaussianConditionalCoefficient,
    gaussianLinearVariance, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

/-- Actual covariance expression of the linear statistic is strictly positive. -/
theorem gaussianLinearVariance_pos (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) :
    0 < gaussianLinearVariance Λ b := by
  rw [← independentVariance_eq_gaussianLinearVariance Λ hΛ b]
  exact add_pos_of_pos_of_nonneg (schurVariance_pos Λ hΛ)
    (mul_nonneg (sq_nonneg _) (le_trans zero_le_one (bobVariance_one_le Λ hΛ)))

/-- Integrability of the actual linear-statistic exponential weight on its exact domain. -/
theorem integrable_classicalLinearMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) {t : ℝ}
    (ht : t * gaussianLinearVariance Λ b < 1) :
    Integrable (classicalLinearMGF n Λ b t) (recordMeasure n) := by
  apply integrable_classicalLinearMGF_schur n Λ hΛ b
  rwa [independentVariance_eq_gaussianLinearVariance Λ hΛ b]

/-- Exact finite-copy MGF for the actual linear form, in recorded covariance parameters. -/
theorem integral_classicalLinearMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (b : ℂ) {t : ℝ}
    (ht : t * gaussianLinearVariance Λ b < 1) :
    (∫ z : Records n, classicalLinearMGF n Λ b t z ∂recordMeasure n) =
      ((1 - t * gaussianLinearVariance Λ b)⁻¹) ^ n := by
  rw [← independentVariance_eq_gaussianLinearVariance Λ hΛ b] at ht ⊢
  exact integral_classicalLinearMGF_schur n Λ hΛ b ht

/-- Bob's actual exponential weight. -/
def classicalBobMGF (n : ℕ) (Λ : ParameterMatrix) (t : ℝ) (z : Records n) : ℝ :=
  Real.exp (t * ‖z.2‖ ^ 2) * classicalDensity n Λ z

 theorem classicalBobMGF_shear (n : ℕ) (Λ : ParameterMatrix) (t : ℝ)
    (z : Records n) :
    classicalBobMGF n Λ t (gaussianRecordShear n (gaussianConditionalCoefficient Λ) z) =
      vectorPairMGF n (bobVariance Λ) (schurVariance Λ) 0 t (Prod.swap z) := by
  simp only [classicalBobMGF, gaussianRecordShear, MeasurableEquiv.coe_mk,
    Equiv.coe_fn_mk, classicalDensity, gaussianConditionalCoefficient,
    add_sub_cancel_right, vectorPairMGF, Prod.fst_swap, Prod.snd_swap,
    zero_smul, add_zero]
  ring

theorem integrable_classicalBobMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ}
    (ht : t * bobVariance Λ < 1) :
    Integrable (classicalBobMGF n Λ t) (recordMeasure n) := by
  apply ((gaussianRecordShear_measurePreserving n (gaussianConditionalCoefficient Λ)).integrable_comp_emb
    (gaussianRecordShear n (gaussianConditionalCoefficient Λ)).measurableEmbedding).mp
  have hi := integrable_vectorPairMGF n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) (schurVariance_pos Λ hΛ)
    (0 : ℂ) (by simpa only [independentVariance, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero] using ht)
  have hswap : MeasurePreserving (Prod.swap : Records n → Records n)
      (recordMeasure n) (recordMeasure n) := Measure.measurePreserving_swap
  apply (hswap.integrable_comp_of_integrable hi).congr
  filter_upwards with z
  exact (classicalBobMGF_shear n Λ t z).symm

/-- Exact MGF of the actual Bob norm, with all `n` original copies retained. -/
theorem integral_classicalBobMGF (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {t : ℝ}
    (ht : t * bobVariance Λ < 1) :
    (∫ z : Records n, classicalBobMGF n Λ t z ∂recordMeasure n) =
      ((1 - t * bobVariance Λ)⁻¹) ^ n := by
  rw [← (gaussianRecordShear_measurePreserving n (gaussianConditionalCoefficient Λ)).integral_comp
    (gaussianRecordShear n (gaussianConditionalCoefficient Λ)).measurableEmbedding]
  simp_rw [classicalBobMGF_shear]
  have hswap : MeasurePreserving (Prod.swap : Records n → Records n)
      (recordMeasure n) (recordMeasure n) := Measure.measurePreserving_swap
  rw [hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  have hi := integral_vectorPairMGF n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) (schurVariance_pos Λ hΛ)
    (0 : ℂ) (by simpa only [independentVariance, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, add_zero] using ht)
  simpa only [independentVariance, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero, schurVariance] using hi

end CVQKD.Parallel.Probability


