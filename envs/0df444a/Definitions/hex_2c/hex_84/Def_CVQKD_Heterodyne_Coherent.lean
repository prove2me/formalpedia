-- Prove2me | Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
-- name    : CVQKD_Heterodyne_Coherent
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:18.470787+00:00
-- url     : https://prove2.me/theorems/2c8406c0-f270-526b-928d-6b3d4b0d5c1f
-- title:
--   CVQKD definitions for Heterodyne / Coherent
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Heterodyne.Coherent` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Ordinary optical coherent vectors in the occupation representation. These are distinct from the four-species SU(2,2) comparison vectors. Specifically, it provides `Amplitudes`, `continuous_opticalCoherent`, `exponentialCoeff`, `exponentialCoeff_conj_mul`, `exponentialCoeff_norm_sq`, `hasSum_exponentialCoeff_inner`, `hasSum_exponentialCoeff_norm_sq`, `hasSum_occupation_prod`, `hasSum_opticalCoeff_norm_sq`, `occupationFactorial_prod`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the continuous heterodyne measurement operators, Gaussian kernels, and moment identities layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Heterodyne.Coherent` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Heterodyne/Coherent.lean#L17-L220

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-! Ordinary optical coherent vectors in the occupation representation.
These are distinct from the four-species SU(2,2) comparison vectors. -/
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate Topology
open MeasureTheory Filter
namespace CVQKD.Heterodyne
open CVQKD.Fock

abbrev Amplitudes (M : Type*) := EuclideanSpace ℂ M

variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
 theorem pi_count_nat :
    (Measure.pi (fun _ : M => (Measure.count : Measure ℕ))) = Measure.count := by
  apply Measure.ext_of_singleton
  intro d
  simp [Measure.pi_singleton]

omit [DecidableEq M] in
/-- Finite products of absolutely summable scalar series, indexed by all occupations. -/
theorem hasSum_occupation_prod {𝕜 : Type*} [RCLike 𝕜]
    (f : M → ℕ → 𝕜) (s : M → 𝕜)
    (hf : ∀ i, Summable (fun k => ‖f i k‖)) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun d : Occupation M => ∏ i, f i (d i)) (∏ i, s i) := by
  have hi (i : M) : Integrable (f i) Measure.count := integrable_count_iff.mpr (hf i)
  have hp := Integrable.fintype_prod hi
  rw [pi_count_nat] at hp
  have he : (∫ d : M → ℕ, ∏ i, f i (d i) ∂Measure.count) = ∏ i, s i := by
    rw [← pi_count_nat, integral_fintype_prod_eq_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [integral_countable (hi i)]
    simpa using (hs i).tsum_eq
  have hsum : HasSum (fun d : M → ℕ => ∏ i, f i (d i)) (∏ i, s i) := by
    have ht := (integrable_count_iff.mp hp).of_norm.hasSum
    rw [← he, integral_countable hp]
    simpa using ht
  exact (Finsupp.equivFunOnFinite.hasSum_iff).mpr hsum

/-- Literal monomial divided by the square root of the occupation factorial. -/
def exponentialCoeff (α : Amplitudes M) (d : Occupation M) : ℂ :=
  (∏ i, α i ^ d i) / (occupationWeight d : ℂ)

/-- The literal normalized ordinary optical coefficient. -/
def opticalCoeff (α : Amplitudes M) (d : Occupation M) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * exponentialCoeff α d

/-- The actual coherent ket, defined as the sum of its occupation coefficients. -/
def opticalCoherent (α : Amplitudes M) : Space M :=
  ∑' d : Occupation M, opticalCoeff α d • occupationKet d

omit [DecidableEq M] in
@[simp] theorem occupationFactorial_prod (d : Occupation M) :
    occupationFactorial d = ∏ i, (d i).factorial :=
  Finsupp.prod_fintype d _ (by simp)

omit [DecidableEq M] in
theorem exponentialCoeff_norm_sq (α : Amplitudes M) (d : Occupation M) :
    ‖exponentialCoeff α d‖ ^ 2 = ∏ i, (‖α i‖ ^ 2) ^ d i / (d i).factorial := by
  rw [exponentialCoeff, norm_div, norm_prod, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, occupationWeight_sq, occupationFactorial_prod]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_pow, ← pow_mul, mul_comm (d i) 2, pow_mul]

omit [DecidableEq M] in
theorem hasSum_exponentialCoeff_norm_sq (α : Amplitudes M) :
    HasSum (fun d : Occupation M => ‖exponentialCoeff α d‖ ^ 2) (Real.exp (‖α‖ ^ 2)) := by
  simp_rw [exponentialCoeff_norm_sq]
  have hf (i : M) : Summable (fun k : ℕ => ‖(‖α i‖ ^ 2) ^ k / (k.factorial : ℝ)‖) := by
    have he (k : ℕ) : ‖(‖α i‖ ^ 2) ^ k / (k.factorial : ℝ)‖ =
        (‖α i‖ ^ 2) ^ k / (k.factorial : ℝ) := Real.norm_of_nonneg (by positivity)
    simpa only [he] using Real.summable_pow_div_factorial (‖α i‖ ^ 2)
  have h := hasSum_occupation_prod (fun i k => (‖α i‖ ^ 2) ^ k / (k.factorial : ℝ))
    (fun i => Real.exp (‖α i‖ ^ 2)) hf
    (fun i => by simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (‖α i‖ ^ 2))
  have hv : (∏ i, Real.exp (‖α i‖ ^ 2)) = Real.exp (‖α‖ ^ 2) := by
    rw [← Real.exp_sum, PiLp.norm_sq_eq_of_L2]
  rwa [hv] at h

omit [DecidableEq M] in
theorem opticalCoeff_norm_sq (α : Amplitudes M) (d : Occupation M) :
    ‖opticalCoeff α d‖ ^ 2 = Real.exp (-‖α‖ ^ 2) * ‖exponentialCoeff α d‖ ^ 2 := by
  rw [opticalCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ← Real.exp_nat_mul]
  congr 2
  ring

omit [DecidableEq M] in
theorem hasSum_opticalCoeff_norm_sq (α : Amplitudes M) :
    HasSum (fun d : Occupation M => ‖opticalCoeff α d‖ ^ 2) 1 := by
  have h := (hasSum_exponentialCoeff_norm_sq α).mul_left (Real.exp (-‖α‖ ^ 2))
  simpa only [← opticalCoeff_norm_sq, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

 def coefficientVector (α : Amplitudes M) : Space M :=
  ⟨opticalCoeff α, memℓp_gen (by simpa using (hasSum_opticalCoeff_norm_sq α).summable)⟩

 theorem coefficientVector_hasSum (α : Amplitudes M) :
    HasSum (fun d : Occupation M => opticalCoeff α d • occupationKet d)
      (coefficientVector α) := by
  have h := lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) (coefficientVector α)
  convert h using 1
  funext d
  ext e
  simp only [lp.coeFn_smul, Pi.smul_apply, occupationKet_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply, coefficientVector]
  split_ifs <;> simp_all

 theorem opticalCoherent_eq_coefficientVector (α : Amplitudes M) :
    opticalCoherent α = coefficientVector α := (coefficientVector_hasSum α).tsum_eq

@[simp] theorem opticalCoherent_apply (α : Amplitudes M) (d : Occupation M) :
    opticalCoherent α d = opticalCoeff α d := by
  rw [opticalCoherent_eq_coefficientVector]
  rfl

/-- The ordinary optical ket is normalized at every amplitude, without a cutoff. -/
@[simp] theorem opticalCoherent_norm (α : Amplitudes M) : ‖opticalCoherent α‖ = 1 := by
  have he : ‖opticalCoherent α‖ ^ 2 = 1 := by
    rw [opticalCoherent_eq_coefficientVector]
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      (coefficientVector α)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, coefficientVector,
      (hasSum_opticalCoeff_norm_sq α).tsum_eq] using hn
  nlinarith [norm_nonneg (opticalCoherent α)]

omit [DecidableEq M] in
theorem exponentialCoeff_conj_mul (α β : Amplitudes M) (d : Occupation M) :
    conj (exponentialCoeff α d) * exponentialCoeff β d =
      ∏ i, (conj (α i) * β i) ^ d i / (d i).factorial := by
  simp only [exponentialCoeff, map_div₀, map_prod, map_pow, Complex.conj_ofReal]
  rw [div_mul_div_comm, occupationWeight_mul_self, occupationFactorial_prod]
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  simp only [mul_pow]

omit [DecidableEq M] in
theorem hasSum_exponentialCoeff_inner (α β : Amplitudes M) :
    HasSum (fun d : Occupation M => conj (exponentialCoeff α d) * exponentialCoeff β d)
      (Complex.exp (inner ℂ α β)) := by
  simp_rw [exponentialCoeff_conj_mul]
  have hf (i : M) : Summable (fun k : ℕ => ‖(conj (α i) * β i) ^ k / (k.factorial : ℂ)‖) := by
    simpa only [norm_div, norm_pow, Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖conj (α i) * β i‖
  have h := hasSum_occupation_prod (fun i k => (conj (α i) * β i) ^ k / (k.factorial : ℂ))
    (fun i => Complex.exp (conj (α i) * β i)) hf
    (fun i => by simpa only [← Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (conj (α i) * β i))
  have hv : (∏ i, Complex.exp (conj (α i) * β i)) = Complex.exp (inner ℂ α β) := by
    rw [← Complex.exp_sum, PiLp.inner_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [RCLike.inner_apply, mul_comm]
  rwa [hv] at h

/-- Exact reproducing kernel of the normalized ordinary optical vectors. -/
theorem opticalCoherent_inner (α β : Amplitudes M) :
    inner ℂ (opticalCoherent α) (opticalCoherent β) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖β‖ ^ 2 / 2) : ℂ) *
        Complex.exp (inner ℂ α β) := by
  rw [lp.inner_eq_tsum]
  simp only [opticalCoherent_apply, RCLike.inner_apply, opticalCoeff,
    map_mul, Complex.conj_ofReal]
  have h := (hasSum_exponentialCoeff_inner α β).mul_left
    ((Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖β‖ ^ 2 / 2) : ℂ))
  convert h.tsum_eq using 1
  congr 1
  funext d
  ring

/-- Optical amplitudes vary continuously in the physical Hilbert norm. -/
theorem continuous_opticalCoherent : Continuous (opticalCoherent : Amplitudes M → Space M) := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun β : Amplitudes M =>
      ‖opticalCoherent β - opticalCoherent α‖ ^ 2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), opticalCoherent_norm, opticalCoherent_inner]
    fun_prop
  have hz : ‖opticalCoherent α - opticalCoherent α‖ ^ 2 = 0 := by simp
  have ht := (Real.continuous_sqrt.comp hc).continuousAt (x := α)
  simpa only [Function.comp_def, hz, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm] using ht.tendsto

@[simp] theorem opticalCoherent_inner_occupationKet (α : Amplitudes M) (d : Occupation M) :
    inner ℂ (opticalCoherent α) (occupationKet d) = conj (opticalCoeff α d) := by
  rw [← inner_conj_symm, occupationKet_inner_vector, opticalCoherent_apply]

/-- Evaluation of every finite polynomial vector, with the ket/bra conjugation explicit. -/
theorem opticalCoherent_inner_polynomial (α : Amplitudes M) (p : MvPolynomial M ℂ) :
    inner ℂ (opticalCoherent α) (polynomialVector p) =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * MvPolynomial.eval (fun i => conj (α i)) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, inner_add_right, hp, hq, mul_add]
  | monomial d a =>
    rw [polynomialVector_monomial, inner_smul_right, opticalCoherent_inner_occupationKet]
    simp only [opticalCoeff, exponentialCoeff, map_mul, map_div₀, Complex.conj_ofReal,
      map_prod, map_pow, MvPolynomial.eval_monomial]
    rw [Finsupp.prod_fintype d (fun i k => conj (α i) ^ k) (by simp)]
    have hw : (occupationWeight d : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne'
    field_simp

end CVQKD.Heterodyne


