-- Prove2me | Definitions.hex_e1.hex_c3.Def_Chemotaxis_PDE_Interval_SpectralDecay
-- name    : Chemotaxis_PDE_Interval_SpectralDecay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:41.649499+00:00
-- url     : https://prove2.me/theorems/e1c32ab9-c661-54a2-bcba-950b7105565a
-- title:
--   Neumann interval spectrum and decay after removal of the constant mode
-- statement:
--   For an interval of length $L$, the spectral definitions record the homogeneous Neumann eigenvalues $\lambda_n=(n\pi/L)^2$ and the designated first nonzero value $\lambda_*=(\pi/L)^2$. For $L>0$, the constant mode has eigenvalue zero, all eigenvalues are nonnegative, and every $n\ne0$ satisfies $\lambda_n\ge\lambda_*>0$, with equality at $n=1$. For complex sequences, the coefficient energy is $E(a)=\sum_n|a_n|^2$. A sequence with finite energy defines an element of $\ell^2(\mathbb N,\mathbb C)$, and every element of that space has finite energy equal to its squared norm. The definitions of the diagonal heat action and the projection off the constant mode are
--   $$
--   (H(t)a)_n=e^{-\lambda_n t}a_n,\qquad (Qa)_n=\begin{cases}0 & n=0,\\ a_n & n\ne0.\end{cases}
--   $$
--   The auxiliary estimates give $|(Qa)_n|^2\le|a_n|^2$ at every index, and $Q$ preserves square summability and does not increase energy on square-summable sequences. For Neumann spectral data with nonnegative eigenvalues and a positive lower bound $\lambda_*$ on nonzero modes, every $t\ge0$ satisfies $|(H(t)a)_n|^2\le|a_n|^2$ for all $a$ and $n$, so the full heat action preserves square summability. Under the same spectral and time hypotheses, $|(H(t)Qa)_n|^2\le e^{-2\lambda_*t}|(Qa)_n|^2$ for every $a$ and $n$. If $Qa$ is square summable, then so is $H(t)Qa$, and $E(H(t)Qa)\le e^{-2\lambda_*t}E(Qa)$.
--
--   The heat action, the projection, and their composition define linear maps on coefficient $\ell^2$. The composition is continuous and satisfies $\|H(t)Qu\|_{\ell^2}\le e^{-\lambda_*t}\|u\|_{\ell^2}$ for every $u\in\ell^2$ and $t\ge0$ under the stated spectral assumptions. Its role is to quantify decay after removal of the constant mode. The corresponding physical-space objects are the unit-interval $L^2$ space and the homogeneous Neumann heat operator composed with $I-P_0$, where $P_0$ projects onto the constants.
-- source:
--   Chemotaxis/PDE/Interval/SpectralDecay.lean, lines 28-446, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fe.hex_52.Def_Chemotaxis_PDE_Interval_HeatKernelGradientEstimates
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.SpectralDecay
open MeasureTheory
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.HeatKernelGradientEstimates
open scoped ENNReal lp
/-- Neumann eigenvalue `λ_n = (nπ/L)^2` on the interval of length `L`. -/
def intervalNeumannEigenvalue (L : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) * Real.pi / L) ^ 2
/-- The first nonzero Neumann eigenvalue on an interval of length `L`. -/
def intervalNeumannFirstNonzero (L : ℝ) : ℝ :=
  (Real.pi / L) ^ 2
/-- Spectral data for the one-dimensional Neumann interval of length `L`. -/
def intervalNeumannSpectrum (L : ℝ) : SpectralData where
  eigenvalue := intervalNeumannEigenvalue L
  firstNonzero := intervalNeumannFirstNonzero L
/-- For `0 < L`, the interval spectrum has first nonzero eigenvalue
`(π/L)^2`. -/
theorem intervalNeumannSpectrum_hasNeumannSpectrum {L : ℝ} (hL : 0 < L) :
    HasNeumannSpectrum (intervalNeumannSpectrum L) := by
  have hfreq_pos : 0 < Real.pi / L := div_pos Real.pi_pos hL
  refine
    { zero_eigenvalue := ?_
      eigenvalue_nonneg := ?_
      eigenvalue_pos_of_ne_zero := ?_
      firstNonzero_pos := ?_
      firstNonzero_le_eigenvalue := ?_ }
  · simp [intervalNeumannSpectrum, intervalNeumannEigenvalue]
  · intro n
    exact sq_nonneg _
  · intro n hn
    have hn_real : (n : ℝ) ≠ 0 := by
      exact_mod_cast hn
    have hmul_ne : (n : ℝ) * Real.pi / L ≠ 0 := by
      exact div_ne_zero (mul_ne_zero hn_real (ne_of_gt Real.pi_pos)) (ne_of_gt hL)
    exact sq_pos_of_ne_zero hmul_ne
  · exact sq_pos_of_ne_zero (ne_of_gt hfreq_pos)
  · intro n hn
    have hn_nat : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hn_real : (1 : ℝ) ≤ n := by
      exact_mod_cast hn_nat
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hle_freq :
        Real.pi / L ≤ (n : ℝ) * (Real.pi / L) :=
      calc
        Real.pi / L = (1 : ℝ) * (Real.pi / L) := by ring
        _ ≤ (n : ℝ) * (Real.pi / L) :=
          mul_le_mul_of_nonneg_right hn_real hfreq_pos.le
    have hright_nonneg : 0 ≤ (n : ℝ) * (Real.pi / L) :=
      mul_nonneg hn_nonneg hfreq_pos.le
    have hsquare :
        (Real.pi / L) ^ 2 ≤ ((n : ℝ) * (Real.pi / L)) ^ 2 :=
      (sq_le_sq₀ hfreq_pos.le hright_nonneg).mpr hle_freq
    simpa [intervalNeumannSpectrum, intervalNeumannEigenvalue,
      intervalNeumannFirstNonzero, mul_div_assoc] using hsquare
/-- Coefficient `ℓ²` energy. -/
def coeffL2Energy (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ ^ 2
/-- Coefficient model of the projection `I - P₀`: remove the constant mode. -/
def removeZeroMode (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else a n
/-- Coefficient model of `e^{tA}`, where `A` has eigenvalues `-λ_n`. -/
def neumannSemigroupCoeff (S : SpectralData) (t : ℝ)
    (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-(S.eigenvalue n) * t) : ℂ) * a n
/-- Package a square-summable coefficient sequence as an element of `ℓ²`. -/
def coeffLp2 (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) : ℓ²(ℕ, ℂ) := by
  refine ⟨a, ?_⟩
  change Memℓp (a : PreLp (fun _ : ℕ => ℂ)) (2 : ℝ≥0∞)
  simpa [Memℓp] using ha
/-- The defining square summability of an `ℓ²` vector. -/
theorem lp2_summable (u : ℓ²(ℕ, ℂ)) :
    Summable fun n : ℕ => ‖u n‖ ^ 2 := by
  have hu : Memℓp (u : PreLp (fun _ : ℕ => ℂ)) (2 : ℝ≥0∞) := u.2
  simpa [Memℓp] using hu
/-- The `ℓ²` norm squared is the coefficient energy. -/
theorem lp2_norm_sq (u : ℓ²(ℕ, ℂ)) :
    ‖u‖ ^ 2 = coeffL2Energy (fun n : ℕ => u n) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum (E := fun _ : ℕ => ℂ)
    (p := (2 : ℝ≥0∞)) hp u
  simpa [coeffL2Energy] using h
theorem removeZeroMode_of_ne_zero {a : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) :
    removeZeroMode a n = a n := by
  simp [removeZeroMode, hn]
theorem removeZeroMode_sq_le (a : ℕ → ℂ) (n : ℕ) :
    ‖removeZeroMode a n‖ ^ 2 ≤ ‖a n‖ ^ 2 := by
  by_cases hn : n = 0
  · simp [removeZeroMode, hn]
  · simp [removeZeroMode, hn]
theorem removeZeroMode_l2_summable {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Summable fun n : ℕ => ‖removeZeroMode a n‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    ha
  intro n
  exact removeZeroMode_sq_le a n
theorem removeZeroMode_l2_energy_le {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    coeffL2Energy (removeZeroMode a) ≤ coeffL2Energy a := by
  have hremove := removeZeroMode_l2_summable ha
  have hle : ∀ n : ℕ, ‖removeZeroMode a n‖ ^ 2 ≤ ‖a n‖ ^ 2 :=
    removeZeroMode_sq_le a
  have htsum := hremove.tsum_le_tsum hle ha
  simpa [coeffL2Energy] using htsum
/-- Pointwise squared multiplier estimate for the full Neumann semigroup. -/
theorem neumannSemigroupCoeff_sq_le_one
    {S : SpectralData} (H : HasNeumannSpectrum S) {t : ℝ} (ht : 0 ≤ t)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖neumannSemigroupCoeff S t a n‖ ^ 2 ≤ ‖a n‖ ^ 2 := by
  have hmul_nonneg : 0 ≤ S.eigenvalue n * t :=
    mul_nonneg (H.eigenvalue_nonneg n) ht
  have hmul : -(S.eigenvalue n) * t ≤ 0 := by
    linarith
  have hexp_le : Real.exp (-(S.eigenvalue n) * t) ≤ 1 := by
    have h := Real.exp_le_exp.mpr hmul
    simpa using h
  have hexp_nonneg : 0 ≤ Real.exp (-(S.eigenvalue n) * t) :=
    Real.exp_nonneg _
  have hnorm_nonneg : 0 ≤ ‖a n‖ := norm_nonneg _
  have hle :
      Real.exp (-(S.eigenvalue n) * t) * ‖a n‖ ≤ 1 * ‖a n‖ :=
    mul_le_mul_of_nonneg_right hexp_le hnorm_nonneg
  calc
    ‖neumannSemigroupCoeff S t a n‖ ^ 2
        = (Real.exp (-(S.eigenvalue n) * t) * ‖a n‖) ^ 2 := by
            rw [neumannSemigroupCoeff, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hexp_nonneg]
    _ ≤ (1 * ‖a n‖) ^ 2 := by
          exact
            (sq_le_sq₀
              (mul_nonneg hexp_nonneg hnorm_nonneg)
              (mul_nonneg zero_le_one hnorm_nonneg)).mpr hle
    _ = ‖a n‖ ^ 2 := by ring
/-- The full Neumann semigroup preserves coefficient square-summability. -/
theorem neumannSemigroupCoeff_l2_summable
    {S : SpectralData} (H : HasNeumannSpectrum S) {t : ℝ} (ht : 0 ≤ t)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ => ‖a n‖ ^ 2) :
    Summable fun n : ℕ => ‖neumannSemigroupCoeff S t a n‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    ha
  intro n
  exact neumannSemigroupCoeff_sq_le_one H ht a n
/-- The diagonal heat multiplier as a linear map on coefficient `ℓ²`. -/
def neumannHeatCoeffLinearMap
    (S : SpectralData) (H : HasNeumannSpectrum S) (t : ℝ) (ht : 0 ≤ t) :
    ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun u := coeffLp2 (neumannSemigroupCoeff S t (fun n : ℕ => u n))
    (neumannSemigroupCoeff_l2_summable H ht (lp2_summable u))
  map_add' u v := by
    ext n
    change neumannSemigroupCoeff S t (fun n : ℕ => (u + v) n) n =
      neumannSemigroupCoeff S t (fun n : ℕ => u n) n +
        neumannSemigroupCoeff S t (fun n : ℕ => v n) n
    unfold neumannSemigroupCoeff
    change (Real.exp (-S.eigenvalue n * t) : ℂ) *
        (((u : ℕ → ℂ) + (v : ℕ → ℂ)) n) =
      (Real.exp (-S.eigenvalue n * t) : ℂ) * (u : ℕ → ℂ) n +
        (Real.exp (-S.eigenvalue n * t) : ℂ) * (v : ℕ → ℂ) n
    rw [Pi.add_apply]
    rw [mul_add]
  map_smul' c u := by
    ext n
    change neumannSemigroupCoeff S t (fun n : ℕ => (c • u) n) n =
      c * neumannSemigroupCoeff S t (fun n : ℕ => u n) n
    unfold neumannSemigroupCoeff
    change (Real.exp (-S.eigenvalue n * t) : ℂ) *
        ((c • (u : ℕ → ℂ)) n) =
      c * ((Real.exp (-S.eigenvalue n * t) : ℂ) * (u : ℕ → ℂ) n)
    rw [Pi.smul_apply]
    simp [smul_eq_mul]
    ring_nf
/-- The coefficient model of `I - P₀` as a linear map on `ℓ²`. -/
def removeZeroModeCoeffLinearMap : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun u := coeffLp2 (removeZeroMode (fun n : ℕ => u n))
    (removeZeroMode_l2_summable (lp2_summable u))
  map_add' u v := by
    ext n
    change removeZeroMode (fun n : ℕ => (u + v) n) n =
      removeZeroMode (fun n : ℕ => u n) n +
        removeZeroMode (fun n : ℕ => v n) n
    by_cases hn : n = 0
    · simp [removeZeroMode, hn]
    · rw [removeZeroMode_of_ne_zero
          (a := fun n : ℕ => (u + v) n) hn,
        removeZeroMode_of_ne_zero (a := fun n : ℕ => u n) hn,
        removeZeroMode_of_ne_zero (a := fun n : ℕ => v n) hn]
      exact Pi.add_apply (u : ℕ → ℂ) (v : ℕ → ℂ) n
  map_smul' c u := by
    ext n
    change removeZeroMode (fun n : ℕ => (c • u) n) n =
      c * removeZeroMode (fun n : ℕ => u n) n
    by_cases hn : n = 0
    · simp [removeZeroMode, hn]
    · simp [removeZeroMode, hn]
/-- Pointwise squared multiplier estimate on the zero-mean subspace. -/
theorem neumannSemigroupCoeff_removeZero_sq_le
    {S : SpectralData} (H : HasNeumannSpectrum S) {t : ℝ} (ht : 0 ≤ t)
    (a : ℕ → ℂ) (n : ℕ) :
    ‖neumannSemigroupCoeff S t (removeZeroMode a) n‖ ^ 2 ≤
      (Real.exp (-S.firstNonzero * t)) ^ 2 * ‖removeZeroMode a n‖ ^ 2 := by
  by_cases hn : n = 0
  · simp [neumannSemigroupCoeff, removeZeroMode, hn]
  · have hLambda : S.firstNonzero ≤ S.eigenvalue n :=
      H.firstNonzero_le_eigenvalue n hn
    have hmul0 : S.firstNonzero * t ≤ S.eigenvalue n * t :=
      mul_le_mul_of_nonneg_right hLambda ht
    have hmul : -(S.eigenvalue n) * t ≤ -S.firstNonzero * t := by
      linarith
    have hexp_le :
        Real.exp (-(S.eigenvalue n) * t) ≤
          Real.exp (-S.firstNonzero * t) :=
      Real.exp_le_exp.mpr hmul
    have hexp_nonneg : 0 ≤ Real.exp (-(S.eigenvalue n) * t) :=
      Real.exp_nonneg _
    have hfirst_nonneg : 0 ≤ Real.exp (-S.firstNonzero * t) :=
      Real.exp_nonneg _
    have hnorm_nonneg : 0 ≤ ‖removeZeroMode a n‖ := norm_nonneg _
    have hle :
        Real.exp (-(S.eigenvalue n) * t) * ‖removeZeroMode a n‖ ≤
          Real.exp (-S.firstNonzero * t) * ‖removeZeroMode a n‖ :=
      mul_le_mul_of_nonneg_right hexp_le hnorm_nonneg
    calc
      ‖neumannSemigroupCoeff S t (removeZeroMode a) n‖ ^ 2
          =
            (Real.exp (-(S.eigenvalue n) * t) *
              ‖removeZeroMode a n‖) ^ 2 := by
              rw [neumannSemigroupCoeff, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hexp_nonneg]
      _ ≤ (Real.exp (-S.firstNonzero * t) *
              ‖removeZeroMode a n‖) ^ 2 := by
            exact
              (sq_le_sq₀
                (mul_nonneg hexp_nonneg hnorm_nonneg)
                (mul_nonneg hfirst_nonneg hnorm_nonneg)).mpr hle
      _ =
          (Real.exp (-S.firstNonzero * t)) ^ 2 *
            ‖removeZeroMode a n‖ ^ 2 := by
            ring
/-- The zero-mean Neumann semigroup preserves coefficient square-summability. -/
theorem neumannSemigroupCoeff_removeZero_l2_summable
    {S : SpectralData} (H : HasNeumannSpectrum S) {t : ℝ} (ht : 0 ≤ t)
    {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => ‖removeZeroMode a n‖ ^ 2) :
    Summable fun n : ℕ =>
      ‖neumannSemigroupCoeff S t (removeZeroMode a) n‖ ^ 2 := by
  apply Summable.of_nonneg_of_le
    (fun n => sq_nonneg _)
    ?_
    (ha.mul_left ((Real.exp (-S.firstNonzero * t)) ^ 2))
  intro n
  exact neumannSemigroupCoeff_removeZero_sq_le H ht a n
/-- Squared `ℓ²`-energy decay for `e^{tA} (I-P₀)`. -/
theorem neumannSemigroupCoeff_removeZero_l2_energy_le
    {S : SpectralData} (H : HasNeumannSpectrum S) {t : ℝ} (ht : 0 ≤ t)
    {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ => ‖removeZeroMode a n‖ ^ 2) :
    coeffL2Energy (neumannSemigroupCoeff S t (removeZeroMode a)) ≤
      (Real.exp (-S.firstNonzero * t)) ^ 2 *
        coeffL2Energy (removeZeroMode a) := by
  have hs :
      Summable fun n : ℕ =>
        ‖neumannSemigroupCoeff S t (removeZeroMode a) n‖ ^ 2 :=
    neumannSemigroupCoeff_removeZero_l2_summable H ht ha
  have hmajor :
      Summable fun n : ℕ =>
        (Real.exp (-S.firstNonzero * t)) ^ 2 *
          ‖removeZeroMode a n‖ ^ 2 :=
    ha.mul_left ((Real.exp (-S.firstNonzero * t)) ^ 2)
  have hle :
      ∀ n : ℕ,
        ‖neumannSemigroupCoeff S t (removeZeroMode a) n‖ ^ 2 ≤
          (Real.exp (-S.firstNonzero * t)) ^ 2 *
            ‖removeZeroMode a n‖ ^ 2 :=
    neumannSemigroupCoeff_removeZero_sq_le H ht a
  have htsum := hs.tsum_le_tsum hle hmajor
  simpa [coeffL2Energy, ha.tsum_mul_left] using htsum
/-- Coefficient model of `e^{tA} (I - P₀)` as a linear map on `ℓ²`. -/
def neumannHeatP0ComplCoeffLinearMap
    (S : SpectralData) (H : HasNeumannSpectrum S) (t : ℝ) (ht : 0 ≤ t) :
    ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) :=
  (neumannHeatCoeffLinearMap S H t ht).comp removeZeroModeCoeffLinearMap
/-- Coefficient operator norm bound for `e^{tA} (I - P₀)`. -/
theorem neumannHeatP0ComplCoeffLinearMap_norm_le
    (S : SpectralData) (H : HasNeumannSpectrum S) (t : ℝ) (ht : 0 ≤ t)
    (u : ℓ²(ℕ, ℂ)) :
    ‖neumannHeatP0ComplCoeffLinearMap S H t ht u‖ ≤
      Real.exp (-S.firstNonzero * t) * ‖u‖ := by
  have hremove :
      Summable fun n : ℕ => ‖removeZeroMode (fun n : ℕ => u n) n‖ ^ 2 :=
    removeZeroMode_l2_summable (lp2_summable u)
  have henergy₁ :=
    neumannSemigroupCoeff_removeZero_l2_energy_le
      (S := S) H ht (a := fun n : ℕ => u n) hremove
  have hproj :=
    removeZeroMode_l2_energy_le (a := fun n : ℕ => u n) (lp2_summable u)
  have henergy :
      coeffL2Energy
          (neumannSemigroupCoeff S t (removeZeroMode (fun n : ℕ => u n))) ≤
        (Real.exp (-S.firstNonzero * t)) ^ 2 *
          coeffL2Energy (fun n : ℕ => u n) := by
    calc
      coeffL2Energy
          (neumannSemigroupCoeff S t (removeZeroMode (fun n : ℕ => u n)))
          ≤ (Real.exp (-S.firstNonzero * t)) ^ 2 *
              coeffL2Energy (removeZeroMode (fun n : ℕ => u n)) := henergy₁
      _ ≤ (Real.exp (-S.firstNonzero * t)) ^ 2 *
              coeffL2Energy (fun n : ℕ => u n) := by
            exact mul_le_mul_of_nonneg_left hproj (sq_nonneg _)
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_tsum_le (E := fun _ : ℕ => ℂ)
    (p := (2 : ℝ≥0∞)) hp
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg u)) ?_
  have hsq := lp2_norm_sq u
  have htarget :
      coeffL2Energy
          (neumannSemigroupCoeff S t (removeZeroMode (fun n : ℕ => u n))) ≤
        (Real.exp (-S.firstNonzero * t) * ‖u‖) ^ 2 := by
    calc
      coeffL2Energy
          (neumannSemigroupCoeff S t (removeZeroMode (fun n : ℕ => u n)))
          ≤ (Real.exp (-S.firstNonzero * t)) ^ 2 *
              coeffL2Energy (fun n : ℕ => u n) := henergy
      _ = (Real.exp (-S.firstNonzero * t) * ‖u‖) ^ 2 := by
            rw [← hsq]
            ring
  simpa [neumannHeatP0ComplCoeffLinearMap, neumannHeatCoeffLinearMap,
    removeZeroModeCoeffLinearMap, coeffLp2, coeffL2Energy] using htarget
/-- Coefficient model of `e^{tA} (I - P₀)` as a continuous linear map. -/
def neumannHeatP0ComplCoeffCLM
    (S : SpectralData) (H : HasNeumannSpectrum S) (t : ℝ) (ht : 0 ≤ t) :
    ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  (neumannHeatP0ComplCoeffLinearMap S H t ht).mkContinuous
    (Real.exp (-S.firstNonzero * t)) (by
      intro u
      exact neumannHeatP0ComplCoeffLinearMap_norm_le S H t ht u)
/-- Physical `L²(0,1)` space with the interval measure used by the heat-kernel
development. -/
abbrev unitIntervalL2 : Type :=
  Lp ℂ 2 (intervalMeasure 1)
/-- Concrete unit-interval operator `e^{tA} (I - P₀)` on physical `L²`. -/
def unitIntervalNeumannHeatSemigroupP0Compl (t : ℝ) (ht : 0 ≤ t) :
    unitIntervalL2 →L[ℂ] unitIntervalL2 :=
  unitIntervalCosineHilbertBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((neumannHeatP0ComplCoeffCLM (intervalNeumannSpectrum 1)
        (intervalNeumannSpectrum_hasNeumannSpectrum zero_lt_one) t ht).comp
      unitIntervalCosineHilbertBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)
end Chemotaxis.PDE.SpectralDecay
end
end


