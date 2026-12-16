-- Prove2me | Definitions.hex_fe.hex_52.Def_Chemotaxis_PDE_Interval_HeatKernelGradientEstimates
-- name    : Chemotaxis_PDE_Interval_HeatKernelGradientEstimates
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:18.004278+00:00
-- url     : https://prove2.me/theorems/fe527ac6-d17e-5779-82b9-c643da9b5fc5
-- title:
--   Neumann cosine coefficients and summability estimates on the unit interval
-- statement:
--   For complex-valued data on $[0,1]$, this collection defines the raw cosine coefficients and their real Neumann normalization for the unnormalized cosine basis. With $n\geq 0$, the definitions are
--   $$
--    c_n(f)=\int_0^1 f(x)\cos(n\pi x)\,dx,\qquad a_0(f)=\operatorname{Re}c_0(f),\qquad a_n(f)=2\operatorname{Re}c_n(f)\quad(n\geq1).
--   $$
--   For integrable $f$, the raw and normalized coefficients are bounded in absolute value by the interval $L^1$ mass and twice that mass, respectively. If $f$ and $|f|^2$ are interval integrable and $x\mapsto f(|x|)$ belongs to $L^2((-1,1])$, the positive-frequency Bessel bound is $\sum_{n\geq1}|c_n(f)|^2\leq \tfrac12\int_0^1|f|^2\,dx$, and the normalized coefficients satisfy $\sum_{n\geq0}|a_n(f)|^2\leq2\int_0^1|f|^2\,dx$. Auxiliary measure facts identify Lebesgue measure restricted to $(0,1]$ with the unit-interval measure and bound the pushforward of Lebesgue measure on $(-1,1]$ under $x\mapsto |x|$ by twice the unit-interval measure. Unit-interval $L^2$ membership supplies both integrability hypotheses and is preserved by even reflection. Each cosine defines an $L^2$ class with the stated pointwise representative almost everywhere. Inner products against these modes give the raw coefficients. The modes are mutually orthogonal and have squared norms $1$ at zero frequency and $1/2$ at positive frequencies. Their span has trivial orthogonal complement. Scaling the positive modes by $\sqrt{2}$ gives an orthonormal Hilbert basis. The collection also defines the reciprocal cubic sequence, with zero term set to zero, and records its nonnegativity and summability. The nonzero reciprocal eigenvalues are summable, as is the single-exponential heat trace at positive time. For $s\geq0$, the auxiliary bound $s^2e^{-s}\leq4$ gives a pointwise bound for the absolute differentiated heat weight by $4/(t^2\pi^3)$ times the reciprocal cubic term for every $t>0$, $x\in\mathbb R$, and $n\geq0$. Factors for the $L^1\to L^\infty$ and $L^\infty\to L^\infty$ gradient estimates are also introduced, with a nonnegativity assertion for the latter constant.
--
--   The basis and coefficient bounds connect interval function spaces to Neumann spectral data. The trace estimates and reciprocal cubic bound provide summability control for the heat series and its spatial derivative.
-- source:
--   Chemotaxis/PDE/Interval/HeatKernelGradientEstimates.lean, lines 21-1126, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7c.hex_69.Def_Chemotaxis_PDE_CosineParsevalTransfer
import Definitions.hex_c7.hex_2e.Def_Chemotaxis_PDE_Interval_HeatKernelLpEstimates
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
open Chemotaxis.PDE
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalDomain
open Chemotaxis.CosineParsevalTransfer
/-- Raw, unnormalized cosine coefficient on the unit interval. -/
def unitIntervalCosineRawCoeff (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * f x
/-- Bessel inequality for the positive-frequency raw cosine coefficients,
transported from AddCircle Fourier Parseval through the even-reflection
bridge. -/
theorem unitIntervalCosineRawCoeff_tsum_sq_le_integral
    {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1)
    (hL2 :
      MemLp (unitIntervalEvenReflection f) 2
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hf_sq : IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) volume 0 1) :
    Summable (fun n : ℕ => ‖unitIntervalCosineRawCoeff f n‖ ^ 2) ∧
      (∑' n : ℕ, ‖unitIntervalCosineRawCoeff f n‖ ^ 2) ≤
        ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  let cZ : ℤ → ℝ := fun k =>
    ‖fourierCoeffOn (show (-1 : ℝ) < 1 by norm_num)
      (unitIntervalEvenReflection f) k‖ ^ 2
  have hsumZ : Summable cZ := by
    exact (hasSum_sq_fourierCoeffOn
      (hab := show (-1 : ℝ) < 1 by norm_num)
      (f := unitIntervalEvenReflection f) hL2).summable
  have hnonneg : ∀ k : ℤ, 0 ≤ cZ k := by
    intro k
    exact sq_nonneg _
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro m n hmn
    exact Int.ofNat.inj hmn
  have hraw_eq :
      (fun n : ℕ => ‖unitIntervalCosineRawCoeff f n‖ ^ 2) =
        fun n : ℕ => cZ (n : ℤ) := by
    funext n
    have hcoeff :=
      unitIntervalEvenReflection_fourierCoeffOn_eq_cosineCoeff
        (f := f) hf (n : ℤ)
    simpa [unitIntervalCosineRawCoeff, cZ] using
      congrArg (fun z : ℂ => ‖z‖) hcoeff.symm
  have hsumNat : Summable (fun n : ℕ => cZ (n : ℤ)) :=
    hsumZ.comp_injective hinj
  refine ⟨?_, ?_⟩
  · simpa [hraw_eq] using hsumNat
  · rw [hraw_eq]
    calc
      (∑' n : ℕ, cZ (n : ℤ)) ≤ ∑' k : ℤ, cZ k :=
        tsum_comp_le_tsum_of_inj hsumZ hnonneg hinj
      _ = ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 :=
        unitIntervalEvenReflection_fourier_parseval_unit_mass hL2 hf_sq
/-- Neumann cosine coefficients normalized for the unnormalized basis
`1, cos(πx), cos(2πx), ...`.  The zeroth mode is unscaled and all positive
cosine modes carry the usual factor `2`. -/
def unitIntervalNeumannCosineCoeff (f : ℝ → ℂ) (n : ℕ) : ℝ :=
  if n = 0 then (unitIntervalCosineRawCoeff f 0).re
  else 2 * (unitIntervalCosineRawCoeff f n).re
/-- The normalized Neumann cosine coefficient map is bounded from interval
`L²` mass to coefficient `ℓ²`, with a nonsharp factor `2`. -/
theorem unitIntervalNeumannCosineCoeff_l2_bound
    {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1)
    (hL2 :
      MemLp (unitIntervalEvenReflection f) 2
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hf_sq : IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) volume 0 1) :
    Summable (fun n : ℕ => (unitIntervalNeumannCosineCoeff f n) ^ 2) ∧
      unitIntervalCosineL2TsumNorm (unitIntervalNeumannCosineCoeff f) ≤
        2 * Real.sqrt (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) := by
  obtain ⟨hraw_sum, hraw_le⟩ :=
    unitIntervalCosineRawCoeff_tsum_sq_le_integral
      (f := f) hf hL2 hf_sq
  let I : ℝ := ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    exact intervalIntegral.integral_nonneg
      (show (0 : ℝ) ≤ 1 by norm_num)
      (fun x _hx => sq_nonneg _)
  have hre_sq_le_norm_sq :
      ∀ z : ℂ, z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z
    simpa [sq] using
      (Complex.re_sq_le_normSq z).trans_eq (Complex.normSq_eq_norm_sq z)
  have hcoeff_sq_le :
      ∀ n : ℕ,
        (unitIntervalNeumannCosineCoeff f n) ^ 2 ≤
          4 * ‖unitIntervalCosineRawCoeff f n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst n
      have hle := hre_sq_le_norm_sq (unitIntervalCosineRawCoeff f 0)
      have hnonneg : 0 ≤ ‖unitIntervalCosineRawCoeff f 0‖ ^ 2 := sq_nonneg _
      simp [unitIntervalNeumannCosineCoeff]
      nlinarith
    · have hle := hre_sq_le_norm_sq (unitIntervalCosineRawCoeff f n)
      simp [unitIntervalNeumannCosineCoeff, hn]
      nlinarith
  have hcoeff_sum :
      Summable fun n : ℕ => (unitIntervalNeumannCosineCoeff f n) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun n => sq_nonneg (unitIntervalNeumannCosineCoeff f n))
      hcoeff_sq_le
      (hraw_sum.mul_left 4)
  have henergy_le :
      unitIntervalCosineL2TsumEnergy (unitIntervalNeumannCosineCoeff f) ≤
        4 * I := by
    calc
      unitIntervalCosineL2TsumEnergy (unitIntervalNeumannCosineCoeff f)
          = ∑' n : ℕ, (unitIntervalNeumannCosineCoeff f n) ^ 2 := rfl
      _ ≤ ∑' n : ℕ, 4 * ‖unitIntervalCosineRawCoeff f n‖ ^ 2 :=
          hcoeff_sum.tsum_le_tsum hcoeff_sq_le (hraw_sum.mul_left 4)
      _ = 4 * (∑' n : ℕ, ‖unitIntervalCosineRawCoeff f n‖ ^ 2) :=
          Summable.tsum_mul_left 4 hraw_sum
      _ ≤ 4 * I :=
          mul_le_mul_of_nonneg_left (by simpa [I] using hraw_le) (by norm_num)
  refine ⟨hcoeff_sum, ?_⟩
  calc
    unitIntervalCosineL2TsumNorm (unitIntervalNeumannCosineCoeff f)
        = Real.sqrt
            (unitIntervalCosineL2TsumEnergy (unitIntervalNeumannCosineCoeff f)) := rfl
    _ ≤ Real.sqrt (4 * I) := Real.sqrt_le_sqrt henergy_le
    _ = 2 * Real.sqrt I := by
          rw [Real.sqrt_mul (show 0 ≤ (4 : ℝ) by norm_num)]
          norm_num
    _ = 2 * Real.sqrt (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) := rfl
/-- The nonzero Neumann reciprocal eigenvalue trace on the unit interval is
summable. -/
theorem unitIntervalCosineReciprocalEigenvalueTerm_summable :
    Summable unitIntervalCosineReciprocalEigenvalueTerm := by
  have hterm :
      ∀ n : ℕ,
        unitIntervalCosineReciprocalEigenvalueTerm n =
          (1 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [unitIntervalCosineReciprocalEigenvalueTerm]
    · have hnR : (n : ℝ) ≠ 0 := by
        exact_mod_cast hn
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      simp [unitIntervalCosineReciprocalEigenvalueTerm, hn,
        unitIntervalCosineEigenvalue]
      field_simp [hnR, hpi]
  have hs :
      Summable
        (fun n : ℕ => (1 / Real.pi ^ 2) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left
      (1 / Real.pi ^ 2)
  exact hs.congr fun n => (hterm n).symm
/-- Reciprocal cubic trace used for absolute convergence of the differentiated
cosine heat series.  The zeroth term is harmless because `0⁻¹ = 0` in Lean's
field convention. -/
def unitIntervalCosineReciprocalCubeTerm (n : ℕ) : ℝ :=
  1 / (n : ℝ) ^ 3
/-- The reciprocal cubic trace is summable. -/
theorem unitIntervalCosineReciprocalCubeTerm_summable :
    Summable unitIntervalCosineReciprocalCubeTerm := by
  change Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3)
  exact Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
/-- The reciprocal cubic summand is nonnegative. -/
theorem unitIntervalCosineReciprocalCubeTerm_nonneg (n : ℕ) :
    0 ≤ unitIntervalCosineReciprocalCubeTerm n := by
  dsimp [unitIntervalCosineReciprocalCubeTerm]
  positivity
/-- Elementary Gaussian-tail estimate used to dominate the differentiated
cosine heat kernel by a reciprocal-cubic trace. -/
lemma real_sq_mul_exp_neg_le_four {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 4 := by
  have hbase : (x / 2) * Real.exp (-(x / 2)) ≤ 1 :=
    real_mul_exp_neg_le_one (by positivity)
  have hbase_nonneg : 0 ≤ (x / 2) * Real.exp (-(x / 2)) := by
    positivity
  have hsq :
      ((x / 2) * Real.exp (-(x / 2))) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hbase_nonneg hbase 2
  calc
    x ^ 2 * Real.exp (-x)
        = 4 * (((x / 2) * Real.exp (-(x / 2))) ^ 2) := by
          rw [mul_pow]
          have hexp_sq :
              Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
            rw [sq, ← Real.exp_add]
            ring_nf
          rw [hexp_sq]
          ring
    _ ≤ 4 * (1 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = 4 := by norm_num
/-- Pointwise absolute bound for the differentiated cosine heat weight. -/
lemma unitIntervalCosineHeatGradientPointWeight_abs_le_reciprocal_cube
    {t : ℝ} (ht : 0 < t) (x : ℝ) (n : ℕ) :
    |unitIntervalCosineHeatGradientPointWeight t x n| ≤
      (4 / (t ^ 2 * Real.pi ^ 3)) *
        unitIntervalCosineReciprocalCubeTerm n := by
  by_cases hn : n = 0
  · subst n
    simp [unitIntervalCosineHeatGradientPointWeight,
      unitIntervalCosineReciprocalCubeTerm, unitIntervalCosineEigenvalue]
  · have hnpos_real : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    let lambda : ℝ := unitIntervalCosineEigenvalue n
    have hlambda_pos : 0 < lambda := by
      dsimp [lambda, unitIntervalCosineEigenvalue]
      exact sq_pos_of_pos (mul_pos hnpos_real hpi_pos)
    let z : ℝ := t * lambda
    have hz_nonneg : 0 ≤ z := by
      dsimp [z]
      positivity
    have hgauss : z ^ 2 * Real.exp (-z) ≤ 4 :=
      real_sq_mul_exp_neg_le_four hz_nonneg
    have hden_pos : 0 < t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3 := by
      positivity
    have hscale_nonneg :
        0 ≤ 1 / (t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by
      positivity
    have hmain :
        (n : ℝ) * Real.pi * Real.exp (-t * lambda) ≤
          4 / (t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by
      calc
        (n : ℝ) * Real.pi * Real.exp (-t * lambda)
            =
              (1 / (t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3)) *
                (z ^ 2 * Real.exp (-z)) := by
              dsimp [z, lambda, unitIntervalCosineEigenvalue]
              field_simp [ne_of_gt ht, ne_of_gt hpi_pos,
                ne_of_gt hnpos_real]
        _ ≤
              (1 / (t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3)) * 4 :=
              mul_le_mul_of_nonneg_left hgauss hscale_nonneg
        _ = 4 / (t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3) := by ring
    have hweight :
        |unitIntervalCosineHeatGradientPointWeight t x n| ≤
          (n : ℝ) * Real.pi * Real.exp (-t * lambda) := by
      dsimp [unitIntervalCosineHeatGradientPointWeight, lambda,
        unitIntervalCosineEigenvalue]
      rw [abs_mul, abs_mul, abs_neg]
      have hfreq_nonneg : 0 ≤ (n : ℝ) * Real.pi := by positivity
      rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hfreq_nonneg]
      calc
        Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2) *
            ((n : ℝ) * Real.pi *
              |Real.sin ((n : ℝ) * Real.pi * x)|)
            ≤
              Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2) *
                ((n : ℝ) * Real.pi * 1) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.abs_sin_le_one _) hfreq_nonneg)
                (Real.exp_nonneg _)
        _ = (n : ℝ) * Real.pi *
              Real.exp (-t * ((n : ℝ) * Real.pi) ^ 2) := by ring
    calc
      |unitIntervalCosineHeatGradientPointWeight t x n|
          ≤ (n : ℝ) * Real.pi * Real.exp (-t * lambda) := hweight
      _ ≤ 4 / (t ^ 2 * Real.pi ^ 3 * (n : ℝ) ^ 3) := hmain
      _ =
          (4 / (t ^ 2 * Real.pi ^ 3)) *
            unitIntervalCosineReciprocalCubeTerm n := by
          dsimp [unitIntervalCosineReciprocalCubeTerm]
          field_simp [ne_of_gt ht, ne_of_gt hpi_pos,
            ne_of_gt hnpos_real]
/-- Raw cosine coefficients are controlled by the interval `L¹` mass. -/
theorem unitIntervalCosineRawCoeff_norm_le_integral_norm
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) (n : ℕ) :
    ‖unitIntervalCosineRawCoeff f n‖ ≤
      ∫ x in (0 : ℝ)..1, ‖f x‖ := by
  unfold unitIntervalCosineRawCoeff
  have hbound :
      ∀ᵐ x ∂(volume : Measure ℝ),
        x ∈ Set.Ioc (0 : ℝ) 1 →
          ‖(Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * f x‖ ≤ ‖f x‖ := by
    exact Filter.Eventually.of_forall fun x _hx => by
      calc
        ‖(Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * f x‖
            = ‖(Real.cos ((n : ℝ) * Real.pi * x) : ℂ)‖ * ‖f x‖ := by
              rw [norm_mul]
        _ ≤ 1 * ‖f x‖ := by
              exact mul_le_mul_of_nonneg_right
                (by
                  rw [Complex.norm_real, Real.norm_eq_abs]
                  exact
                    Real.abs_cos_le_one ((n : ℝ) * Real.pi * x))
                (norm_nonneg _)
        _ = ‖f x‖ := by ring
  exact intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun x : ℝ =>
      (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * f x)
    (g := fun x : ℝ => ‖f x‖)
    (show (0 : ℝ) ≤ 1 by norm_num) hbound hf.norm
/-- Normalized Neumann cosine coefficients are controlled by twice the
interval `L¹` mass. -/
theorem unitIntervalNeumannCosineCoeff_abs_le_two_integral_norm
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) (n : ℕ) :
    |unitIntervalNeumannCosineCoeff f n| ≤
      2 * ∫ x in (0 : ℝ)..1, ‖f x‖ := by
  let I : ℝ := ∫ x in (0 : ℝ)..1, ‖f x‖
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    exact intervalIntegral.integral_nonneg
      (show (0 : ℝ) ≤ 1 by norm_num)
      (fun x _hx => norm_nonneg (f x))
  have hraw :=
    unitIntervalCosineRawCoeff_norm_le_integral_norm
      (f := f) hf n
  have hre :
      |(unitIntervalCosineRawCoeff f n).re| ≤ I := by
    exact (RCLike.abs_re_le_norm (unitIntervalCosineRawCoeff f n)).trans
      (by simpa [I] using hraw)
  by_cases hn : n = 0
  · subst n
    rw [unitIntervalNeumannCosineCoeff, if_pos (rfl : (0 : ℕ) = 0)]
    exact hre.trans (by nlinarith)
  · have htwo : (0 : ℝ) ≤ 2 := by norm_num
    rw [unitIntervalNeumannCosineCoeff, if_neg hn, abs_mul, abs_of_nonneg htwo]
    exact mul_le_mul_of_nonneg_left hre htwo
/-- The single-exponential cosine heat trace is summable at positive time. -/
lemma unitIntervalCosineHeatTrace_single_exp_summable {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ =>
      Real.exp (-t * unitIntervalCosineEigenvalue n) := by
  have ht2 : 0 < t / 2 := by positivity
  have h :=
    unitIntervalCosineHeatTrace_summable
      (t := t / 2) ht2 unitIntervalCosineReciprocalEigenvalueTerm_summable
  refine h.congr ?_
  intro n
  congr 1
  ring
/-- The half-open unit-interval Lebesgue restriction used by interval
integrals agrees with `intervalMeasure 1`; endpoints are null. -/
theorem unitIntervalIocMeasure_eq_intervalMeasure :
    volume.restrict (Set.Ioc (0 : ℝ) 1) = intervalMeasure 1 := by
  unfold intervalMeasure intervalSet
  exact restrict_Ioc_eq_restrict_Icc
/-- Unit-interval `L²` membership gives interval integrability of the input. -/
theorem unitInterval_memLp_two_intervalIntegrable
    {f : ℝ → ℂ}
    (hf_mem : MemLp f (2 : ℝ≥0∞) (intervalMeasure 1)) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)]
  change Integrable f (volume.restrict (Set.Ioc (0 : ℝ) 1))
  rw [unitIntervalIocMeasure_eq_intervalMeasure]
  exact hf_mem.integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
/-- Unit-interval `L²` membership gives interval integrability of `‖f‖²`. -/
theorem unitInterval_memLp_two_norm_sq_intervalIntegrable
    {f : ℝ → ℂ}
    (hf_mem : MemLp f (2 : ℝ≥0∞) (intervalMeasure 1)) :
    IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)]
  change Integrable (fun x : ℝ => ‖f x‖ ^ 2)
    (volume.restrict (Set.Ioc (0 : ℝ) 1))
  rw [unitIntervalIocMeasure_eq_intervalMeasure]
  exact hf_mem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
/-- The absolute-value map sends Lebesgue measure on `(-1,1]` to a measure
dominated by twice the unit-interval measure.  This is the measure-theoretic
input for transporting `L²` membership through the even reflection. -/
theorem unitInterval_abs_map_restrict_le_two_intervalMeasure :
    Measure.map (fun x : ℝ => |x|)
        (volume.restrict (Set.Ioc (-1 : ℝ) 1)) ≤
      (2 : ℝ≥0∞) • intervalMeasure 1 := by
  refine Measure.le_iff.2 ?_
  intro s hs
  rw [Measure.map_apply continuous_abs.measurable hs]
  rw [Measure.restrict_apply (continuous_abs.measurable hs)]
  let A : Set ℝ := (fun x : ℝ => |x|) ⁻¹' s ∩ Set.Ioc (-1 : ℝ) 1
  let P : Set ℝ := s ∩ Set.Icc (0 : ℝ) 1
  let B : Set ℝ := s ∩ Set.Ioo (0 : ℝ) 1
  let N : Set ℝ := (fun x : ℝ => -x) ⁻¹' B
  change volume A ≤ ((2 : ℝ≥0∞) • intervalMeasure 1) s
  have hsubset : A ⊆ P ∪ N := by
    intro x hx
    rcases hx with ⟨hxs, hxI⟩
    by_cases hx0 : 0 ≤ x
    · left
      refine ⟨?_, ?_⟩
      · simpa [abs_of_nonneg hx0] using hxs
      · exact ⟨hx0, hxI.2⟩
    · right
      have hxlt : x < 0 := lt_of_not_ge hx0
      have hnegpos : 0 < -x := neg_pos.mpr hxlt
      have hneglt : -x < 1 := by linarith [hxI.1]
      refine ⟨?_, ?_⟩
      · simpa [abs_of_neg hxlt] using hxs
      · exact ⟨hnegpos, hneglt⟩
  have hA_le_union : volume A ≤ volume (P ∪ N) :=
    measure_mono hsubset
  have hB_meas : MeasurableSet B := by
    exact hs.inter (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))
  have hN_eq_B : volume N = volume B := by
    have hmap :=
      Measure.map_apply (μ := (volume : Measure ℝ))
        (f := fun x : ℝ => -x) continuous_neg.measurable
        (s := B) hB_meas
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    change volume ((fun x : ℝ => -x) ⁻¹' B) = volume B
    exact hmap.symm
  have hP_le : volume P ≤ intervalMeasure 1 s := by
    unfold intervalMeasure intervalSet P
    rw [Measure.restrict_apply hs]
  have hB_le : volume B ≤ intervalMeasure 1 s := by
    have hB_subset : B ⊆ s ∩ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨hx.1, ⟨hx.2.1.le, hx.2.2.le⟩⟩
    calc
      volume B ≤ volume (s ∩ Set.Icc (0 : ℝ) 1) :=
        measure_mono hB_subset
      _ = intervalMeasure 1 s := by
        unfold intervalMeasure intervalSet
        rw [Measure.restrict_apply hs]
  calc
    volume A ≤ volume (P ∪ N) := hA_le_union
    _ ≤ volume P + volume N := measure_union_le P N
    _ = volume P + volume B := by rw [hN_eq_B]
    _ ≤ intervalMeasure 1 s + intervalMeasure 1 s :=
      add_le_add hP_le hB_le
    _ = ((2 : ℝ≥0∞) • intervalMeasure 1) s := by
      rw [Measure.smul_apply]
      simp [two_mul]
/-- Unit-interval `L²` membership is stable under even reflection to
`(-1,1]`. -/
theorem unitIntervalEvenReflection_memLp_two
    {f : ℝ → ℂ}
    (hf_mem : MemLp f (2 : ℝ≥0∞) (intervalMeasure 1)) :
    MemLp (unitIntervalEvenReflection f) 2
      (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
  have hmap :
      MemLp f (2 : ℝ≥0∞) (Measure.map (fun x : ℝ => |x|) μ) := by
    exact hf_mem.of_measure_le_smul
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (by
        simpa [μ] using unitInterval_abs_map_restrict_le_two_intervalMeasure)
  have hcomp :
      MemLp (f ∘ fun x : ℝ => |x|) (2 : ℝ≥0∞) μ := by
    exact hmap.comp_of_map continuous_abs.aemeasurable
  have hsimpa := hcomp
  exact hsimpa
/-- Each raw unit-interval cosine mode belongs to the concrete interval
`L²` space. -/
theorem unitIntervalCosine_memLp_two (n : ℕ) :
    MemLp
      (fun x : ℝ => (Real.cos ((n : ℝ) * Real.pi * x) : ℂ))
      (2 : ℝ≥0∞) (intervalMeasure 1) := by
  refine MemLp.of_bound ?_ (1 : ℝ) ?_
  · have hcont :
        Continuous
          (fun x : ℝ => (Real.cos ((n : ℝ) * Real.pi * x) : ℂ)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Complex.norm_real]
      simpa [Real.norm_eq_abs] using
        Real.abs_cos_le_one ((n : ℝ) * Real.pi * x)
/-- The raw cosine mode as an element of interval `L²`. -/
def unitIntervalCosineLp (n : ℕ) :
    Lp ℂ 2 (intervalMeasure 1) :=
  MemLp.toLp
    (fun x : ℝ => (Real.cos ((n : ℝ) * Real.pi * x) : ℂ))
    (unitIntervalCosine_memLp_two n)
/-- The `Lp` representative of the raw cosine mode is the pointwise cosine
mode almost everywhere. -/
theorem unitIntervalCosineLp_coeFn (n : ℕ) :
    unitIntervalCosineLp n
      =ᵐ[intervalMeasure 1]
        fun x : ℝ => (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) := by
  exact MemLp.coeFn_toLp (unitIntervalCosine_memLp_two n)
/-- Inner products against the raw `L²` cosine modes are exactly the raw
cosine coefficients used in the Fourier-to-cosine Parseval bridge. -/
theorem unitIntervalCosineLp_inner_eq_coeff
    (n : ℕ) (g : Lp ℂ 2 (intervalMeasure 1)) :
    inner ℂ (unitIntervalCosineLp n) g =
      ∫ x in (0 : ℝ)..1,
        (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * g x := by
  calc
    inner ℂ (unitIntervalCosineLp n) g
        = ∫ x : ℝ, inner ℂ (unitIntervalCosineLp n x) (g x)
            ∂ intervalMeasure 1 := by
          have hsimpa := (L2.inner_def (𝕜 := ℂ) (unitIntervalCosineLp n) g)
          simp only [RCLike.inner_apply] at hsimpa ⊢; exact hsimpa
    _ = ∫ x : ℝ,
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * g x
            ∂ intervalMeasure 1 := by
          apply integral_congr_ae
          filter_upwards [unitIntervalCosineLp_coeFn n] with x hx
          rw [hx]
          rw [RCLike.inner_apply']
          have hstar :
              (starRingEnd ℂ)
                  ((Real.cos ((n : ℝ) * Real.pi * x) : ℂ)) =
                (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) := by
            simpa using
              Complex.conj_ofReal ((Real.cos ((n : ℝ) * Real.pi * x)))
          rw [hstar]
    _ = ∫ x : ℝ,
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * g x
            ∂ volume.restrict (Set.Ioc (0 : ℝ) 1) := by
          rw [unitIntervalIocMeasure_eq_intervalMeasure]
    _ = ∫ x in (0 : ℝ)..1,
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * g x := by
          rw [intervalIntegral.integral_of_le
            (show (0 : ℝ) ≤ 1 by norm_num)]
/-- The raw cosine modes are total in interval `L²`: their closed linear span
has trivial orthogonal complement. -/
theorem unitIntervalCosineLp_span_orthogonal_eq_bot :
    (Submodule.span ℂ
      (Set.range unitIntervalCosineLp :
        Set (Lp ℂ 2 (intervalMeasure 1))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hg_mem : MemLp (fun x : ℝ => g x) (2 : ℝ≥0∞) (intervalMeasure 1) :=
    Lp.memLp g
  have hcoeff :
      ∀ n : ℕ,
        ∫ x in (0 : ℝ)..1,
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) * g x = 0 := by
    intro n
    have hcos_mem :
        unitIntervalCosineLp n ∈
          Submodule.span ℂ
            (Set.range unitIntervalCosineLp :
              Set (Lp ℂ 2 (intervalMeasure 1))) :=
      Submodule.subset_span (Set.mem_range_self n)
    have hinner :
        inner ℂ (unitIntervalCosineLp n) g = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (K := Submodule.span ℂ
          (Set.range unitIntervalCosineLp :
            Set (Lp ℂ 2 (intervalMeasure 1))))
        hcos_mem hg
    simpa [unitIntervalCosineLp_inner_eq_coeff n g] using hinner
  have hae :
      (fun x : ℝ => g x)
        =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
    unitIntervalCosine_nat_total_ae_zero
      (f := fun x : ℝ => g x)
      (unitInterval_memLp_two_intervalIntegrable hg_mem)
      (unitIntervalEvenReflection_memLp_two hg_mem)
      (unitInterval_memLp_two_norm_sq_intervalIntegrable hg_mem)
      hcoeff
  rw [unitIntervalIocMeasure_eq_intervalMeasure] at hae
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr hae
/-- Inner products of raw interval `L²` cosine modes are the corresponding
complex interval integrals. -/
theorem unitIntervalCosineLp_inner_eq_integral (m n : ℕ) :
    inner ℂ (unitIntervalCosineLp m) (unitIntervalCosineLp n) =
      ∫ x in (0 : ℝ)..1,
        (Real.cos ((m : ℝ) * Real.pi * x) : ℂ) *
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) := by
  rw [unitIntervalCosineLp_inner_eq_coeff]
  apply intervalIntegral.integral_congr_ae_restrict
  have hcoe := unitIntervalCosineLp_coeFn n
  have hle :
      volume.restrict (Set.uIoc (0 : ℝ) 1) ≤ intervalMeasure 1 := by
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    unfold intervalMeasure intervalSet
    exact Measure.restrict_mono (by
      intro x hx
      exact ⟨hx.1.le, hx.2⟩) le_rfl
  have hcoeI :
      (fun x : ℝ => unitIntervalCosineLp n x)
        =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)]
          fun x : ℝ => (Real.cos ((n : ℝ) * Real.pi * x) : ℂ) := by
    exact ae_mono hle hcoe
  filter_upwards [hcoeI] with x hx
  rw [hx]
/-- The complex cosine-product integral is the complexification of the real
cosine-product integral from `CosineSpectrum`. -/
theorem unitIntervalCosine_complex_integral_eq_real (m n : ℕ) :
    (∫ x in (0 : ℝ)..1,
        (Real.cos ((m : ℝ) * Real.pi * x) : ℂ) *
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ)) =
      ((∫ x in (0 : ℝ)..1,
            Chemotaxis.CosineSpectrum.cosineMode m x *
            Chemotaxis.CosineSpectrum.cosineMode n x : ℝ) : ℂ) := by
  calc
    (∫ x in (0 : ℝ)..1,
        (Real.cos ((m : ℝ) * Real.pi * x) : ℂ) *
          (Real.cos ((n : ℝ) * Real.pi * x) : ℂ))
        = ∫ x in (0 : ℝ)..1,
            ((Chemotaxis.CosineSpectrum.cosineMode m x *
              Chemotaxis.CosineSpectrum.cosineMode n x : ℝ) : ℂ) := by
          apply intervalIntegral.integral_congr
          intro x _hx
          simp [Chemotaxis.CosineSpectrum.cosineMode]
    _ = ((∫ x in (0 : ℝ)..1,
          Chemotaxis.CosineSpectrum.cosineMode m x *
            Chemotaxis.CosineSpectrum.cosineMode n x : ℝ) : ℂ) := by
          simpa using
            (intervalIntegral.integral_ofReal
              (a := (0 : ℝ)) (b := 1) (μ := volume)
              (f := fun x : ℝ =>
                Chemotaxis.CosineSpectrum.cosineMode m x *
                  Chemotaxis.CosineSpectrum.cosineMode n x))
theorem unitIntervalCosineLp_inner_eq_zero_of_ne {m n : ℕ} (hmn : m ≠ n) :
    inner ℂ (unitIntervalCosineLp m) (unitIntervalCosineLp n) = 0 := by
  rw [unitIntervalCosineLp_inner_eq_integral,
    unitIntervalCosine_complex_integral_eq_real,
    Chemotaxis.CosineSpectrum.cosineMode_orthogonal hmn]
  norm_num
theorem unitIntervalCosineLp_inner_self_zero :
    inner ℂ (unitIntervalCosineLp 0) (unitIntervalCosineLp 0) = 1 := by
  rw [unitIntervalCosineLp_inner_eq_integral,
    unitIntervalCosine_complex_integral_eq_real,
    Chemotaxis.CosineSpectrum.cosineMode_self_integral_zero]
  norm_num
theorem unitIntervalCosineLp_inner_self_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    inner ℂ (unitIntervalCosineLp n) (unitIntervalCosineLp n) = 1 / 2 := by
  rw [unitIntervalCosineLp_inner_eq_integral,
    unitIntervalCosine_complex_integral_eq_real,
    Chemotaxis.CosineSpectrum.cosineMode_self_integral_of_ne_zero hn]
  norm_num
/-- The normalized Neumann cosine modes in interval `L²`: constant mode
`1`, and positive modes `sqrt 2 * cos(nπx)`. -/
def unitIntervalNormalizedCosineLp (n : ℕ) :
    Lp ℂ 2 (intervalMeasure 1) :=
  if n = 0 then unitIntervalCosineLp 0
  else (Real.sqrt 2 : ℂ) • unitIntervalCosineLp n
theorem unitIntervalNormalizedCosineLp_orthonormal :
    Orthonormal ℂ unitIntervalNormalizedCosineLp := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  by_cases hmn : m = n
  · subst n
    by_cases hm0 : m = 0
    · subst m
      simpa [unitIntervalNormalizedCosineLp] using
        unitIntervalCosineLp_inner_self_zero
    · have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        rw [← sq]
        exact Real.sq_sqrt (by norm_num)
      have hsqrt_star :
          (starRingEnd ℂ) (Real.sqrt 2 : ℂ) =
            (Real.sqrt 2 : ℂ) := by
        simp
      have hsqrt_sq_complex :
          (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        norm_num [← Complex.ofReal_mul, hsqrt_sq]
      have hnorm :
          unitIntervalNormalizedCosineLp m =
            (Real.sqrt 2 : ℂ) • unitIntervalCosineLp m := by
        simp [unitIntervalNormalizedCosineLp, hm0]
      have hinner_norm :
          inner ℂ (unitIntervalNormalizedCosineLp m)
              (unitIntervalNormalizedCosineLp m) = 1 := by
        calc
          inner ℂ (unitIntervalNormalizedCosineLp m)
              (unitIntervalNormalizedCosineLp m)
              = (Real.sqrt 2 : ℂ) *
                  ((Real.sqrt 2 : ℂ) * (1 / 2 : ℂ)) := by
                rw [hnorm, inner_smul_left, inner_smul_right, hsqrt_star,
                  unitIntervalCosineLp_inner_self_of_ne_zero hm0]
          _ = (1 : ℂ) := by
                rw [← mul_assoc, hsqrt_sq_complex]
                norm_num
      simpa using hinner_norm
  · have hraw :
        inner ℂ (unitIntervalCosineLp m) (unitIntervalCosineLp n) = 0 :=
      unitIntervalCosineLp_inner_eq_zero_of_ne hmn
    by_cases hm0 : m = 0
    · subst m
      have hn0 : n ≠ 0 := by
        intro hn
        exact hmn hn.symm
      have hnormn :
          unitIntervalNormalizedCosineLp n =
            (Real.sqrt 2 : ℂ) • unitIntervalCosineLp n := by
        simp [unitIntervalNormalizedCosineLp, hn0]
      have hnorm0 :
          unitIntervalNormalizedCosineLp 0 = unitIntervalCosineLp 0 := by
        simp [unitIntervalNormalizedCosineLp]
      rw [hnorm0, hnormn, inner_smul_right, hraw]
      simp [hmn]
    · by_cases hn0 : n = 0
      · subst n
        have hnormm :
            unitIntervalNormalizedCosineLp m =
              (Real.sqrt 2 : ℂ) • unitIntervalCosineLp m := by
          simp [unitIntervalNormalizedCosineLp, hm0]
        have hnorm0 :
            unitIntervalNormalizedCosineLp 0 = unitIntervalCosineLp 0 := by
          simp [unitIntervalNormalizedCosineLp]
        rw [hnormm, hnorm0, inner_smul_left, hraw]
        simp [hmn]
      · have hnormm :
            unitIntervalNormalizedCosineLp m =
              (Real.sqrt 2 : ℂ) • unitIntervalCosineLp m := by
          simp [unitIntervalNormalizedCosineLp, hm0]
        have hnormn :
            unitIntervalNormalizedCosineLp n =
              (Real.sqrt 2 : ℂ) • unitIntervalCosineLp n := by
          simp [unitIntervalNormalizedCosineLp, hn0]
        rw [hnormm, hnormn, inner_smul_left, inner_smul_right, hraw]
        simp [hmn]
/-- The normalized cosine modes are complete in interval `L²`. -/
theorem unitIntervalNormalizedCosineLp_span_orthogonal_eq_bot :
    (Submodule.span ℂ
      (Set.range unitIntervalNormalizedCosineLp :
        Set (Lp ℂ 2 (intervalMeasure 1))))ᗮ = ⊥ := by
  let rawSpan : Submodule ℂ (Lp ℂ 2 (intervalMeasure 1)) :=
    Submodule.span ℂ
      (Set.range unitIntervalCosineLp :
        Set (Lp ℂ 2 (intervalMeasure 1)))
  let normSpan : Submodule ℂ (Lp ℂ 2 (intervalMeasure 1)) :=
    Submodule.span ℂ
      (Set.range unitIntervalNormalizedCosineLp :
        Set (Lp ℂ 2 (intervalMeasure 1)))
  have hle : rawSpan ≤ normSpan := by
    refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨n, rfl⟩
    by_cases hn : n = 0
    · subst n
      have hnorm : unitIntervalNormalizedCosineLp 0 = unitIntervalCosineLp 0 := by
        simp [unitIntervalNormalizedCosineLp]
      rw [← hnorm]
      exact Submodule.subset_span (Set.mem_range_self 0)
    · have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast
          (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
      have hnorm :
          unitIntervalNormalizedCosineLp n =
            (Real.sqrt 2 : ℂ) • unitIntervalCosineLp n := by
        simp [unitIntervalNormalizedCosineLp, hn]
      have hmem :
          unitIntervalNormalizedCosineLp n ∈ normSpan :=
        Submodule.subset_span (Set.mem_range_self n)
      have heq :
          unitIntervalCosineLp n =
            ((Real.sqrt 2 : ℂ)⁻¹) • unitIntervalNormalizedCosineLp n := by
        calc
          unitIntervalCosineLp n =
              (1 : ℂ) • unitIntervalCosineLp n := by simp
          _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)) •
                unitIntervalCosineLp n := by
              rw [inv_mul_cancel₀ hsqrt_ne]
          _ = ((Real.sqrt 2 : ℂ)⁻¹) •
                ((Real.sqrt 2 : ℂ) • unitIntervalCosineLp n) := by
              rw [smul_smul]
          _ = ((Real.sqrt 2 : ℂ)⁻¹) • unitIntervalNormalizedCosineLp n := by
              rw [← hnorm]
      rw [heq]
      exact Submodule.smul_mem normSpan _ hmem
  apply le_antisymm
  · rw [← unitIntervalCosineLp_span_orthogonal_eq_bot]
    exact Submodule.orthogonal_le hle
  · exact bot_le
/-- The complete Hilbert basis of interval `L²` formed by the normalized
Neumann cosine modes. -/
def unitIntervalCosineHilbertBasis :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (intervalMeasure 1)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    unitIntervalNormalizedCosineLp_orthonormal
    unitIntervalNormalizedCosineLp_span_orthogonal_eq_bot
/-- Full-line `L¹ → L∞` heat-gradient factor used by the helper-operator
bound below. -/
def heatGradientL1LinftyFactor (t : ℝ) : ℝ :=
  ((1 / (2 * t)) * (1 / Real.sqrt (4 * Real.pi * t))) *
    (Real.sqrt (1 / (4 * t)))⁻¹
/-- Concrete `L∞ → L∞` heat-kernel gradient constant `Cgrad = 1/√π`,
appearing in the parabolic-gain inequality
`|∂ₓ S(t) f|_∞ ≤ (1/√π) · t^{-1/2} · ‖f‖_∞`. -/
def heatGradientLinftyLinftyConstant : ℝ := 1 / Real.sqrt Real.pi
theorem heatGradientLinftyLinftyConstant_nonneg :
    0 ≤ heatGradientLinftyLinftyConstant := by
  unfold heatGradientLinftyLinftyConstant
  positivity
end Chemotaxis.HeatKernelGradientEstimates
end
end


