-- Prove2me | Definitions.hex_e8.hex_46.Def_Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
-- name    : Chemotaxis_PDE_Interval_IntervalSemigroupNeumann
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:30:01.329598+00:00
-- url     : https://prove2.me/theorems/e846112c-0d8b-5e81-86ae-519d1baa0982
-- title:
--   Neumann Cosine Heat Evolution and Duhamel Source Regularity on the Unit Interval
-- statement:
--   On $[0,1]$, the Neumann cosine eigenvalues are $\lambda_n=(n\pi)^2$ for $n=0,1,\ldots$, with modes $\cos(n\pi x)$ extended to $x\in\mathbb R$. For real $t$ and a real sequence $a=(a_n)_{n\ge 0}$, the cosine heat value has the series representation
--   $$
--   H_a(t,x)=\sum_{n=0}^{\infty}e^{-t\lambda_n}a_n\cos(n\pi x).
--   $$
--   The representation has no positivity or boundedness hypothesis. For every $t>0$, the sequence $(e^{-t\lambda_n})_{n\ge 0}$ is summable. If $|a_n|\le M$ for every $n$ for a fixed real $M$, then $(\lambda_n|e^{-t\lambda_n}a_n|)_{n\ge 0}$ is also summable at each $t>0$. The elementary estimate $y e^{-y}\le 1$ for $y\ge 0$ is auxiliary.
--
--   Under the same coefficient bound, both $H_a$ and the series obtained by replacing each cosine mode by its second spatial derivative $-\lambda_n\cos(n\pi x)$ are jointly continuous on $[\delta,\infty)\times\mathbb R$ for every $\delta>0$ and on $(0,\infty)\times\mathbb R$. Write $S(t)f$ for the full Neumann heat semigroup on the unit interval. For each $t>0$, the endpoint identities are
--   $$
--   \partial_x H_a(t,0)=\partial_x H_a(t,1)=0,
--   \qquad
--   \partial_x(S(t)f)(0)=\partial_x(S(t)f)(1)=0.
--   $$
--   The first pair assumes the bound on $a_n$. The second assumes that $f$ is continuous on $\mathbb R$ and that its cosine coefficients on $[0,1]$ are bounded in absolute value by a fixed real constant for all modes. Two auxiliary facts concern endpoint differentiation. A real cosine series with coefficients $b_n$ has zero derivative at $0$ if $\sum_{n=0}^{\infty}\lambda_n|b_n|<\infty$. Also, if $\alpha<\beta$ and two $C^1$ functions on $\mathbb R$ agree on $(\alpha,\beta)$, their derivatives agree at both $\alpha$ and $\beta$.
--
--   For a real source $f(s,x)$, let $c_n(s)$ denote the cosine coefficients of its spatial slice on $[0,1]$. Assume that for every $s\ge 0$ the slice has weak $H^2$ regularity on the unit interval and its first spatial derivative has zero trace at both endpoints. Suppose a fixed $C\ge 0$ satisfies $|c_0(s)|\le C$ and $|c_k(s)|\le C/(k\pi)^2$ for every $s\ge 0$ and every integer $k\ge 1$. For each mode $n$, assume $c_n$ is differentiable at every $s\in\mathbb R$ and $c_n'$ is continuous on $\mathbb R$. Assume also that a fixed real $D$ satisfies $|c_n'(s)|\le D$ for every $s\ge 0$ and every $n$. The construction equips the source coefficients with a summable envelope $E_0=C$ and $E_k=C/(k\pi)^2$ for $k\ge 1$, with $|c_n(s)|\le E_n$ for every $s\ge 0$ and every $n$, together with their continuous time derivatives and the bound $D$ on those derivatives for nonnegative time.
--
--   Together these statements establish positive-time joint continuity for the cosine heat series and its second spatial series, identify the homogeneous Neumann endpoint identities for the cosine evolution and the full semigroup, and supply the coefficient envelope and time regularity data for the Duhamel source in the semigroup-smoothed first Picard iterate.
-- source:
--   Chemotaxis/PDE/Interval/IntervalSemigroupNeumann.lean, lines 33-448, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_dc.hex_ed.Def_Chemotaxis_PDE_Interval_IntervalResolverPositivity
import Definitions.hex_ab.hex_49.Def_Chemotaxis_PDE_Interval_IntervalWeakNeumannSourceDecay
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalDomainRegularityBootstrap
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
theorem heatCoeff_eigenvalue_summable {t : ℝ} (ht : 0 < t)
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    Summable (fun n => unitIntervalCosineEigenvalue n *
      |Real.exp (-t * unitIntervalCosineEigenvalue n) * a n|) := by
  have ht2 : 0 < t / 2 := by linarith
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg
      (by unfold unitIntervalCosineEigenvalue; positivity)
      (abs_nonneg _))
  · intro n
    simp only [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hMn : |a n| ≤ |M| := le_trans (hM n) (le_abs_self M)
    have heig_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    calc unitIntervalCosineEigenvalue n *
          (Real.exp (-t * unitIntervalCosineEigenvalue n) * |a n|)
        ≤ unitIntervalCosineEigenvalue n *
          (Real.exp (-t * unitIntervalCosineEigenvalue n) * |M|) := by
          apply mul_le_mul_of_nonneg_left _ heig_nn
          exact mul_le_mul_of_nonneg_left hMn (Real.exp_nonneg _)
      _ = (unitIntervalCosineEigenvalue n *
            Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n)) *
          (|M| * Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n)) := by
          rw [show -t * unitIntervalCosineEigenvalue n =
            -(t / 2) * unitIntervalCosineEigenvalue n +
              -(t / 2) * unitIntervalCosineEigenvalue n by ring,
            Real.exp_add]; ring
      _ ≤ (1 / (t / 2)) *
          (|M| * Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          rw [le_div_iff₀ ht2]
          have hcx_nn : 0 ≤ (t / 2) * unitIntervalCosineEigenvalue n :=
            mul_nonneg ht2.le heig_nn
          calc unitIntervalCosineEigenvalue n *
                  Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n) * (t / 2)
              = ((t / 2) * unitIntervalCosineEigenvalue n) *
                  Real.exp (-((t / 2) * unitIntervalCosineEigenvalue n)) := by ring_nf
            _ ≤ 1 := real_mul_exp_neg_le_one hcx_nn
      _ = (|M| / (t / 2)) *
          Real.exp (-(t / 2) * unitIntervalCosineEigenvalue n) := by ring
  · exact (unitIntervalCosineHeatTrace_single_exp_summable ht2).mul_left (|M| / (t / 2))
theorem unitIntervalCosineHeatValue_eq_cosineCoeffSeries
    (t : ℝ) (a : ℕ → ℝ) :
    unitIntervalCosineHeatValue t a =
      fun x => ∑' n, (Real.exp (-t * unitIntervalCosineEigenvalue n) * a n) *
        cosineMode n x := by
  funext x
  simp only [unitIntervalCosineHeatValue, unitIntervalCosineHeatPointWeight,
    unitIntervalCosineMode]
  congr 1; funext n
  simp only [cosineMode]; ring
theorem unitIntervalCosineHeatValue_deriv_at_zero
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    deriv (unitIntervalCosineHeatValue t a) 0 = 0 := by
  rw [unitIntervalCosineHeatValue_eq_cosineCoeffSeries]
  exact cosineCoeffSeries_deriv_at_zero (heatCoeff_eigenvalue_summable ht hM)
theorem unitIntervalCosineHeatValue_deriv_at_one
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    deriv (unitIntervalCosineHeatValue t a) 1 = 0 := by
  rw [unitIntervalCosineHeatValue_eq_cosineCoeffSeries]
  exact cosineCoeffSeries_deriv_at_one (heatCoeff_eigenvalue_summable ht hM)
theorem deriv_eq_left_of_eqOn_Ioo_of_contDiff
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (heq : Set.EqOn f g (Set.Ioo a b)) :
    deriv f a = deriv g a := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hdeq : ∀ x ∈ Set.Ioo a b, deriv f x = deriv g x := fun x hx =>
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz => heq hz))
  have heq_filter : (deriv f) =ᶠ[nhdsWithin a (Set.Ioi a)] (deriv g) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact hdeq x hx
  exact tendsto_nhds_unique
    ((hdf.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    (((hdg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' heq_filter.symm)
theorem deriv_eq_right_of_eqOn_Ioo_of_contDiff
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (heq : Set.EqOn f g (Set.Ioo a b)) :
    deriv f b = deriv g b := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hdeq : ∀ x ∈ Set.Ioo a b, deriv f x = deriv g x := fun x hx =>
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz => heq hz))
  have heq_filter : (deriv f) =ᶠ[nhdsWithin b (Set.Iio b)] (deriv g) := by
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    exact hdeq x hx
  exact tendsto_nhds_unique
    ((hdf.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    (((hdg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' heq_filter.symm)
theorem intervalFullSemigroupOperator_neumann_at_zero
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M) :
    deriv (fun x => intervalFullSemigroupOperator t f x) 0 = 0 := by
  have hkernel := fun x y => intervalNeumannFullKernel_cosineKernel_identity ht x y
  have hC2_S := intervalFullSemigroupOperator_contDiff_two_of_kernel_formula
    t ht f hf hM (fun x => hkernel x)
  have hC2_H := unitIntervalCosineHeatValue_contDiff_two ht hM
  have heq_Ioo : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (unitIntervalCosineHeatValue t (cosineCoeffs f)) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula
      t ht f hf x hx (hkernel x)
  rw [deriv_eq_left_of_eqOn_Ioo_of_contDiff (by norm_num : (0:ℝ) < 1)
    (hC2_S.of_le (by norm_num)) (hC2_H.of_le (by norm_num)) heq_Ioo]
  exact unitIntervalCosineHeatValue_deriv_at_zero ht hM
theorem intervalFullSemigroupOperator_neumann_at_one
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ n, |cosineCoeffs f n| ≤ M) :
    deriv (fun x => intervalFullSemigroupOperator t f x) 1 = 0 := by
  have hkernel := fun x y => intervalNeumannFullKernel_cosineKernel_identity ht x y
  have hC2_S := intervalFullSemigroupOperator_contDiff_two_of_kernel_formula
    t ht f hf hM (fun x => hkernel x)
  have hC2_H := unitIntervalCosineHeatValue_contDiff_two ht hM
  have heq_Ioo : Set.EqOn (fun x => intervalFullSemigroupOperator t f x)
      (unitIntervalCosineHeatValue t (cosineCoeffs f)) (Set.Ioo (0 : ℝ) 1) :=
    fun x hx => intervalFullSemigroupOperator_eq_cosineHeatValue_of_kernel_formula
      t ht f hf x hx (hkernel x)
  rw [deriv_eq_right_of_eqOn_Ioo_of_contDiff (by norm_num : (0:ℝ) < 1)
    (hC2_S.of_le (by norm_num)) (hC2_H.of_le (by norm_num)) heq_Ioo]
  exact unitIntervalCosineHeatValue_deriv_at_one ht hM
end Chemotaxis.IntervalSemigroupNeumann
end

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalDomainRegularityBootstrap
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift)
/-- **Joint continuity of cosine heat value** on `[δ, ∞) × ℝ` for fixed `δ > 0`.
Each term is jointly continuous; the Weierstrass-M bound `e^{-δλₙ}M` is
summable by `unitIntervalCosineHeatTrace_single_exp_summable`. -/
theorem unitIntervalCosineHeatValue_continuousOn_Ici_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatValue p.1 a p.2)
      (Set.Ici δ ×ˢ Set.univ) := by
  simp only [unitIntervalCosineHeatValue]
  refine continuousOn_tsum
    (fun n => ?_) ((unitIntervalCosineHeatTrace_single_exp_summable hδ).mul_right M) ?_
  · -- Per-term continuity: (t,x) ↦ exp(-t·λₙ) · cos(nπx) · aₙ
    simp only [unitIntervalCosineHeatPointWeight, unitIntervalCosineMode]
    fun_prop
  · intro n ⟨t, x⟩ ⟨ht, _⟩
    simp only [unitIntervalCosineHeatPointWeight, unitIntervalCosineMode, Set.mem_Ici] at ht ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have heig_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    have h1 : |Real.exp (-t * unitIntervalCosineEigenvalue n)| ≤
        Real.exp (-δ * unitIntervalCosineEigenvalue n) := by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp_of_le (by nlinarith)
    have h2 : |Real.cos (↑n * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have h3 : |a n| ≤ M := hM n
    calc |Real.exp (-t * unitIntervalCosineEigenvalue n)| *
            |Real.cos (↑n * Real.pi * x)| * |a n|
        ≤ Real.exp (-δ * unitIntervalCosineEigenvalue n) * 1 * M :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_nonneg _))
            h3 (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) zero_le_one)
      _ = Real.exp (-δ * unitIntervalCosineEigenvalue n) * M := by ring
/-- **Joint continuity of the cosine heat value** on `(0, ∞) × ℝ`.
Covers any `(t₀, x₀)` with `t₀ > 0` by choosing `δ = t₀/2`. -/
theorem unitIntervalCosineHeatValue_continuousOn_Ioi_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatValue p.1 a p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ht₀x₀
  have ht₀ : 0 < t₀ := ht₀x₀.1
  have hδ : 0 < t₀ / 2 := by linarith
  -- ContinuousOn on Ici(t₀/2)×univ, and that set is a nhd of (t₀,x₀)
  have hcon := unitIntervalCosineHeatValue_continuousOn_Ici_prod hM hδ
  have hmem : (t₀, x₀) ∈ Set.Ici (t₀ / 2) ×ˢ Set.univ :=
    ⟨by simp [Set.mem_Ici]; linarith, Set.mem_univ _⟩
  have hnhd : Set.Ici (t₀ / 2) ×ˢ Set.univ ∈ nhds (t₀, x₀) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith : t₀ / 2 < t₀)) Filter.univ_mem
  exact (hcon.continuousAt hnhd).continuousWithinAt
/-- **Joint continuity of secondValue** on `[δ,∞) × ℝ`. -/
theorem unitIntervalCosineHeatSecondValue_continuousOn_Ici_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatSecondValue p.1 a p.2)
      (Set.Ici δ ×ˢ Set.univ) := by
  simp only [unitIntervalCosineHeatSecondValue]
  refine continuousOn_tsum
    (fun n => ?_)
    (heatCoeff_eigenvalue_summable hδ hM)
    ?_
  · -- Per-term continuity: (t,x) ↦ exp(-t·λₙ)·(−(nπ)²·cos(nπx))·aₙ
    simp only [unitIntervalCosineHeatSecondPointWeight]
    fun_prop
  · intro n ⟨t, x⟩ ⟨ht, _⟩
    simp only [unitIntervalCosineHeatSecondPointWeight,
      Set.mem_Ici] at ht ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have heig_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    -- LHS = |exp(-t·λₙ)| · |-(nπ)²·cos(nπx)| · |aₙ|
    -- ≤ exp(-δ·λₙ) · (nπ)² · |aₙ|  = eigenvalue n · exp(-δ·λₙ) · |aₙ|
    have h_exp : |Real.exp (-t * unitIntervalCosineEigenvalue n)| ≤
        Real.exp (-δ * unitIntervalCosineEigenvalue n) := by
      rw [abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp_of_le (by nlinarith)
    have h_trig : |-(↑n * Real.pi) ^ 2 * Real.cos (↑n * Real.pi * x)| ≤
        unitIntervalCosineEigenvalue n := by
      calc |-(↑n * Real.pi) ^ 2 * Real.cos (↑n * Real.pi * x)|
          = |(-(↑n * Real.pi) ^ 2)| * |Real.cos (↑n * Real.pi * x)| := abs_mul _ _
        _ ≤ (↑n * Real.pi) ^ 2 * 1 := by
            gcongr
            · rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (↑n * Real.pi) ^ 2)]
            · exact Real.abs_cos_le_one _
        _ = unitIntervalCosineEigenvalue n := by
            simp [unitIntervalCosineEigenvalue]
    calc |Real.exp (-t * unitIntervalCosineEigenvalue n)| *
            |-(↑n * Real.pi) ^ 2 * Real.cos (↑n * Real.pi * x)| * |a n|
        ≤ Real.exp (-δ * unitIntervalCosineEigenvalue n) *
            unitIntervalCosineEigenvalue n * |a n| :=
          mul_le_mul
            (mul_le_mul h_exp h_trig (abs_nonneg _) (Real.exp_nonneg _))
            le_rfl (abs_nonneg _)
            (mul_nonneg (Real.exp_nonneg _) heig_nn)
      _ = unitIntervalCosineEigenvalue n *
          |Real.exp (-δ * unitIntervalCosineEigenvalue n) * a n| := by
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]; ring
/-- **Joint continuity of secondValue** on `(0,∞) × ℝ`. -/
theorem unitIntervalCosineHeatSecondValue_continuousOn_Ioi_prod
    {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    ContinuousOn
      (fun p : ℝ × ℝ => unitIntervalCosineHeatSecondValue p.1 a p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ht₀x₀
  have ht₀ : 0 < t₀ := ht₀x₀.1
  have hδ : 0 < t₀ / 2 := by linarith
  have hcon := unitIntervalCosineHeatSecondValue_continuousOn_Ici_prod hM hδ
  have hmem : (t₀, x₀) ∈ Set.Ici (t₀ / 2) ×ˢ Set.univ :=
    ⟨by simp [Set.mem_Ici]; linarith, Set.mem_univ _⟩
  have hnhd : Set.Ici (t₀ / 2) ×ˢ Set.univ ∈ nhds (t₀, x₀) :=
    prod_mem_nhds (Ici_mem_nhds (by linarith : t₀ / 2 < t₀)) Filter.univ_mem
  exact (hcon.continuousAt hnhd).continuousWithinAt
end Chemotaxis.IntervalSemigroupNeumann
end

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalSemigroupNeumann
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalFullKernelInterchange
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalDomainRegularityBootstrap
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift)
open Chemotaxis.IntervalDomain (intervalDomainLift)
/-- **H²-Neumann source → DuhamelSourceTimeC1** for the semigroup-smoothed
first Picard iterate.  If `f` has `IntervalWeakH2Neumann` at each time
`s ≥ 0`, with uniform H² bound and uniformly bounded time derivative of
its cosine coefficients, then the cosine coefficients of `f` satisfy
`DuhamelSourceTimeC1`. -/
noncomputable def duhamelSourceTimeC1_of_H2Neumann_timeC1
    {f : ℝ → ℝ → ℝ}
    (_hH2 : ∀ s, 0 ≤ s → IntervalWeakH2Neumann (f s))
    {C : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ s, 0 ≤ s → ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs (f s) k| ≤ C / ((k : ℝ) * Real.pi) ^ 2)
    {adot : ℝ → ℕ → ℝ}
    (hderiv : ∀ s n, HasDerivAt (fun r => cosineCoeffs (f r) n) (adot s n) s)
    (hadotcont : ∀ n, Continuous (fun s => adot s n))
    {Mdot : ℝ}
    (hMdot : ∀ s, 0 ≤ s → ∀ n, |adot s n| ≤ Mdot)
    (ha0_bound : ∀ s, 0 ≤ s → |cosineCoeffs (f s) 0| ≤ C) :
    DuhamelSourceTimeC1 (fun s n => cosineCoeffs (f s) n) where
  adot := adot
  hderiv := hderiv
  hadotcont := hadotcont
  envelope := fun n => if n = 0 then C else C / ((n : ℝ) * Real.pi) ^ 2
  henv_summable := by
    refine Summable.of_norm_bounded_eventually_nat
      (reciprocalSquareTerm_summable.mul_left (C / Real.pi ^ 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Real.norm_eq_abs]
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc |C / ((n : ℝ) * Real.pi) ^ 2|
        = C / ((n : ℝ) * Real.pi) ^ 2 := by
          rw [abs_of_nonneg (div_nonneg hC (by positivity))]
      _ = C / Real.pi ^ 2 * reciprocalSquareTerm n := by
          rw [reciprocalSquareTerm, mul_pow]
          field_simp [ne_of_gt hn_pos, Real.pi_ne_zero]
      _ ≤ C / Real.pi ^ 2 * reciprocalSquareTerm n := le_rfl
  henv_bound := by
    intro s hs n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [↓reduceIte]; exact ha0_bound s hs
    · rw [if_neg (Nat.ne_of_gt hn)]
      exact hdecay s hs n hn
  derivBound := Mdot
  hderivBound := hMdot
end Chemotaxis.IntervalSemigroupNeumann
end


