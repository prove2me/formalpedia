-- Prove2me | Definitions.hex_11.hex_67.Def_Chemotaxis_PDE_Interval_IntervalSemigroupConeAtoms
-- name    : Chemotaxis_PDE_Interval_IntervalSemigroupConeAtoms
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:49:55.554563+00:00
-- url     : https://prove2.me/theorems/1167c1d1-11d8-5e14-a5ca-ba5acf48c354
-- title:
--   Scalar multiplication, composition, order preservation and strict positivity for the Neumann heat propagator
-- statement:
--   Let $I=[0,1]$ and let $S(t)$ be the full heat propagator on $I$ with homogeneous Neumann conditions at both endpoints. The propagator integrates against Lebesgue measure restricted to $I$. For $t>0$, its kernel $K_t$ includes all direct and reflected Gaussian images with period $2$.
--   $$
--   G_t(z)=\frac{e^{-z^2/(4t)}}{\sqrt{4\pi t}},\qquad K_t(x,y)=\sum_{k\in\mathbb Z}\bigl(G_t(x-y+2k)+G_t(x+y+2k)\bigr),\qquad (S(t)f)(x)=\int_I K_t(x,y)f(y)\,dy.
--   $$
--   The normalized cosine coefficients are $a_0(f)=\int_I f(y)\,dy$ and $a_n(f)=2\int_I f(y)\cos(n\pi y)\,dy$ for integers $n\ge 1$. As auxiliary facts, for every $t>0$ and every $z\in\mathbb R$, the Gaussian $G_t(z)$ is nonnegative and strictly positive and the series $\sum_{k\in\mathbb Z}G_t(z+2k)$ converges. For each such $t$ and every real $x$, $K_t(x,\cdot)$ is integrable on $I$. The kernel is nonnegative and in fact strictly positive for every real $x,y$.
--
--   The propagator satisfies the following identities and inequalities under the respective hypotheses below.
--   $$
--   \begin{aligned}
--   (S(t)(cf))(x)&=c(S(t)f)(x),\\
--   (S(s)S(t)f)(x)&=(S(s+t)f)(x),\\
--   \bigl(S(t-s)(cS(s)f)\bigr)(x)&=c(S(t)f)(x),\\
--   (S(t)f)(x)&\le (S(t)g)(x),\\
--   0&<(S(t)f)(x).
--   \end{aligned}
--   $$
--   The first identity holds for all real $t,c,x$ and every real-valued function $f$ on $\mathbb R$. Both composition identities require $f$ to be continuous on $\mathbb R$ and a real $M$ such that $|a_n(f)|\le M$ for every integer $n\ge 0$. The unscaled identity holds for $s,t>0$ and $x\in I$. The scaled identity holds for $0<s<t$, every real $c$ and $x\in I$. For the comparison inequality, assume $t>0$, that $f$ and $g$ are real-valued functions on $\mathbb R$ and almost everywhere strongly measurable for Lebesgue measure restricted to $I$, and that real bounds $M_f,M_g$ satisfy $|f(y)|\le M_f$ and $|g(y)|\le M_g$ for every real $y$. If $f(y)\le g(y)$ for every real $y$, the inequality holds for every real $x$. The same conclusion holds if the order assumption is imposed only for $y\in I$, with the global bounds unchanged. For the strict inequality, assume $t>0$, that $f$ is continuous and nonnegative on $I$, and that there exists $y_0\in I$ with $f(y_0)>0$. Then the inequality holds for every real $x$.
--
--   These facts provide the propagation rules used in cone comparisons on the unit interval. The scaled composition identity combines successive heat evolutions with a scalar factor, the interval-relative comparison transfers pointwise order without requiring order outside the interval, and strict positivity applies at every positive time even when the initial profile vanishes at an endpoint.
-- source:
--   Chemotaxis/PDE/Interval/IntervalSemigroupConeAtoms.lean, lines 37-290, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d8.hex_be.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSupBound
import Definitions.hex_48.hex_af.Def_Chemotaxis_PDE_Interval_IntervalSemigroupComposition
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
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
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalSemigroupComposition
noncomputable section
namespace Chemotaxis.IntervalSemigroupConeAtoms
/-- Scalar linearity of the full Neumann propagator. -/
theorem intervalFullSemigroupOperator_const_mul
    (t c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalFullSemigroupOperator t (fun y => c * f y) x
      = c * intervalFullSemigroupOperator t f x := by
  unfold intervalFullSemigroupOperator
  calc (∫ y, intervalNeumannFullKernel t x y * (c * f y)
        ∂(Chemotaxis.IntervalDomain.intervalMeasure 1))
      = ∫ y, c * (intervalNeumannFullKernel t x y * f y)
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
        congr 1; funext y; ring
    _ = c * ∫ y, intervalNeumannFullKernel t x y * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) :=
        integral_const_mul c _
/-- **Composition + scalar linearity on cone elements**:
`S(t−s)(c·S(s)f)(x) = c·S(t)f(x)` for `0 < s < t`, on `[0,1]`. -/
theorem intervalFullSemigroupOperator_comp_const_mul
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs f n| ≤ M) (c : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalFullSemigroupOperator (t - s)
        (fun y => c * intervalFullSemigroupOperator s f y) x
      = c * intervalFullSemigroupOperator t f x := by
  rw [intervalFullSemigroupOperator_const_mul]
  congr 1
  have hcomp := intervalFullSemigroupOperator_comp
    (sub_pos.mpr hst) hs hf hM hx
  have hts : t - s + s = t := by ring
  rw [hcomp, hts]
/-- Icc-relative monotonicity: the propagator only sees `[0,1]`, so the
comparison hypothesis is only needed there.  This is the form the cone
preservation uses (the cone inequalities hold on `[0,1]` only). -/
theorem intervalFullSemigroupOperator_mono_of_le_on_Icc
    {t : ℝ} (ht : 0 < t) {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    (hg_meas : AEStronglyMeasurable g
      (Chemotaxis.IntervalDomain.intervalMeasure 1))
    {Mf Mg : ℝ} (hf_bdd : ∀ y, |f y| ≤ Mf) (hg_bdd : ∀ y, |g y| ≤ Mg)
    (hfg : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ g y) (x : ℝ) :
    intervalFullSemigroupOperator t f x
      ≤ intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  have hK_int := Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_integrable ht x
  have hint : ∀ {h : ℝ → ℝ} {Mh : ℝ},
      AEStronglyMeasurable h (Chemotaxis.IntervalDomain.intervalMeasure 1) →
      (∀ y, |h y| ≤ Mh) →
      Integrable (fun y => intervalNeumannFullKernel t x y * h y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    intro h Mh hh_meas hh_bdd
    have hmul : Integrable (fun y => h y * intervalNeumannFullKernel t x y)
        (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
      hK_int.bdd_mul hh_meas
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; exact hh_bdd y)
    exact hmul.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  apply integral_mono_ae (hint hf_meas hf_bdd) (hint hg_meas hg_bdd)
  simp only [Chemotaxis.IntervalDomain.intervalMeasure,
    Chemotaxis.IntervalDomain.intervalSet]
  refine (ae_restrict_iff' measurableSet_Icc).mpr
    (Filter.Eventually.of_forall fun y hy => ?_)
  exact mul_le_mul_of_nonneg_left (hfg y hy)
    (Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_nonneg ht x y)
/-- Strict pointwise positivity of the full Neumann kernel (copy of the
file-private lemma in IntervalDuhamelIntegrability.lean): the `k = 0`
lattice term is a positive Gaussian and all terms are nonnegative. -/
 theorem kernel_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < intervalNeumannFullKernel t x y := by
  rw [Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel]
  have hsumA := Chemotaxis.IntervalNeumannFullKernel.latticeGaussianSummable ht (x - y)
  have hsumB := Chemotaxis.IntervalNeumannFullKernel.latticeGaussianSummable ht (x + y)
  have hsum : Summable (fun k : ℤ =>
      heatKernel t (x - y + 2 * (k : ℝ)) + heatKernel t (x + y + 2 * (k : ℝ))) :=
    hsumA.add hsumB
  have hle : heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
        heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ))
      ≤ (∑' k : ℤ, (heatKernel t (x - y + 2 * (k : ℝ)) +
        heatKernel t (x + y + 2 * (k : ℝ)))) := by
    simpa using hsum.sum_le_tsum ({(0 : ℤ)} : Finset ℤ)
      (fun k _hk => add_nonneg (heatKernel_nonneg ht _) (heatKernel_nonneg ht _))
  have hpos : 0 < heatKernel t (x - y + 2 * ((0 : ℤ) : ℝ)) +
      heatKernel t (x + y + 2 * ((0 : ℤ) : ℝ)) :=
    add_pos (heatKernel_pos ht _) (heatKernel_pos ht _)
  exact lt_of_lt_of_le hpos hle
/-- **Strict positivity of the propagator**: for `t > 0` and a continuous
nonnegative input that is positive SOMEWHERE on `[0,1]`, the propagated
value is strictly positive at EVERY point.  This is the instant
positivization that the cone route uses on positive initial data (which
may vanish on the boundary). -/
theorem intervalFullSemigroupOperator_pos
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1) (hf_pos : 0 < f y₀)
    (x : ℝ) :
    0 < intervalFullSemigroupOperator t f x := by
  -- Locate a small closed interval J around y₀ inside [0,1] where
  -- f > f y₀ / 2.
  have hcw : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) y₀ := hf_cont y₀ hy₀
  have hev : ∀ᶠ y in nhdsWithin y₀ (Set.Icc (0 : ℝ) 1), f y₀ / 2 < f y :=
    hcw.eventually (eventually_gt_nhds (by linarith))
  rw [Filter.eventually_iff, mem_nhdsWithin] at hev
  obtain ⟨U, hU_open, hy₀U, hUsub⟩ := hev
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀U
  set a : ℝ := max 0 (y₀ - r / 2) with ha_def
  set b : ℝ := min 1 (y₀ + r / 2) with hb_def
  have hab : a < b := by
    rcases lt_or_eq_of_le hy₀.2 with hlt | heq
    · -- y₀ < 1
      have hb1 : y₀ < b := lt_min hlt (by linarith)
      have ha1 : a ≤ y₀ := max_le hy₀.1 (by linarith)
      linarith
    · -- y₀ = 1
      have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
      have hb1 : b = 1 := by
        rw [hb_def]
        exact min_eq_left (by linarith)
      rw [hb1]
      exact ha1
  have hJsub01 : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    constructor
    · exact le_trans (le_max_left 0 _) hy.1
    · exact le_trans hy.2 (min_le_left 1 _)
  have hJball : Set.Icc a b ⊆ Metric.ball y₀ r := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have h1 : y₀ - r / 2 ≤ a := le_max_right 0 _
    have h2 : b ≤ y₀ + r / 2 := min_le_right 1 _
    constructor
    · linarith [hy.1, hy.2]
    · linarith [hy.1, hy.2]
  have hJf : ∀ y ∈ Set.Icc a b, f y₀ / 2 < f y := by
    intro y hy
    exact hUsub ⟨hball (hJball hy), hJsub01 hy⟩
  -- Kernel minimum on J is positive.
  have hKcont : ContinuousOn (fun y => intervalNeumannFullKernel t x y)
      (Set.Icc a b) :=
    (Chemotaxis.IntervalNeumannFullKernel.continuousOn_intervalNeumannFullKernel_snd
      ht x).mono hJsub01
  have hJne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨y₁, hy₁J, hy₁min⟩ := isCompact_Icc.exists_isMinOn hJne hKcont
  set κ : ℝ := intervalNeumannFullKernel t x y₁ with hκ_def
  have hκ_pos : 0 < κ := kernel_pos ht x y₁
  -- Integrability and a.e. nonnegativity of the integrand.
  have hbound : ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    exact ⟨C, fun y hy => (Real.norm_eq_abs (f y) ▸ hC y hy)⟩
  obtain ⟨C, hC⟩ := hbound
  have hf_meas : AEStronglyMeasurable f
      (Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    simp only [Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    exact hf_cont.aestronglyMeasurable measurableSet_Icc
  have hf_bdd_ae : ∀ᵐ y ∂(Chemotaxis.IntervalDomain.intervalMeasure 1),
      ‖f y‖ ≤ C := by
    simp only [Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]; exact hC y hy)
  have hK_int :=
    Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_integrable ht x
  have hint : Integrable (fun y => intervalNeumannFullKernel t x y * f y)
      (Chemotaxis.IntervalDomain.intervalMeasure 1) :=
    (hK_int.bdd_mul hf_meas hf_bdd_ae).congr
      (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hnonneg_ae : 0 ≤ᵐ[Chemotaxis.IntervalDomain.intervalMeasure 1]
      fun y => intervalNeumannFullKernel t x y * f y := by
    simp only [Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun y hy =>
        mul_nonneg
          (Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel_nonneg
            ht x y)
          (hf_nonneg y hy))
  -- Restrict the integral to J and bound below by a positive constant.
  have hJ_le : (∫ y in Set.Icc a b, intervalNeumannFullKernel t x y * f y
        ∂(Chemotaxis.IntervalDomain.intervalMeasure 1))
      ≤ ∫ y, intervalNeumannFullKernel t x y * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) :=
    setIntegral_le_integral hint hnonneg_ae
  have hμJ : (Chemotaxis.IntervalDomain.intervalMeasure 1) (Set.Icc a b) ≠ ⊤ := by
    simp only [Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet]
    rw [Measure.restrict_apply measurableSet_Icc]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc])
      (measure_mono Set.inter_subset_left)
  have hJ_lb : (κ * (f y₀ / 2)) *
        (Chemotaxis.IntervalDomain.intervalMeasure 1).real (Set.Icc a b)
      ≤ ∫ y in Set.Icc a b, intervalNeumannFullKernel t x y * f y
          ∂(Chemotaxis.IntervalDomain.intervalMeasure 1) := by
    apply setIntegral_ge_of_const_le_real measurableSet_Icc hμJ
    · intro y hy
      have hKy : κ ≤ intervalNeumannFullKernel t x y := isMinOn_iff.mp hy₁min y hy
      have hfy : f y₀ / 2 ≤ f y := (hJf y hy).le
      exact mul_le_mul hKy hfy (by linarith) (le_trans hκ_pos.le hKy)
    · exact hint.integrableOn
  have hμJ_real : (Chemotaxis.IntervalDomain.intervalMeasure 1).real (Set.Icc a b)
      = b - a := by
    simp only [Chemotaxis.IntervalDomain.intervalMeasure,
      Chemotaxis.IntervalDomain.intervalSet, MeasureTheory.measureReal_def]
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left hJsub01, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
  have hpos : 0 < (κ * (f y₀ / 2)) *
      (Chemotaxis.IntervalDomain.intervalMeasure 1).real (Set.Icc a b) := by
    rw [hμJ_real]
    have : 0 < b - a := by linarith
    positivity
  unfold intervalFullSemigroupOperator
  linarith
end Chemotaxis.IntervalSemigroupConeAtoms
end
end


