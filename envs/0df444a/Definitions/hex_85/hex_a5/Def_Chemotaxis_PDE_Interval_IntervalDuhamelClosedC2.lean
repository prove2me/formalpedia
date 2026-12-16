-- Prove2me | Definitions.hex_85.hex_a5.Def_Chemotaxis_PDE_Interval_IntervalDuhamelClosedC2
-- name    : Chemotaxis_PDE_Interval_IntervalDuhamelClosedC2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:50:15.227308+00:00
-- url     : https://prove2.me/theorems/85a56188-bd06-56ae-a71d-2b24a8224ed8
-- title:
--   Neumann cosine regularity for the spectral Duhamel term
-- statement:
--   Write $k_n=n\pi$ and $\lambda_n=k_n^2$ for $n\ge0$. For the unit-interval Neumann heat flow, the second spatial derivative weight is $-\lambda_n$ times the value weight $e^{-r\lambda_n}\cos(k_nx)$ and equals its time derivative. If $r>0$ and $|a_n|\le M$ for every $n\ge0$, the time derivative at $r$ and the second spatial derivative at any $x\in\mathbb R$ of the cosine heat value both equal
--   $$
--   -\sum_{n=0}^{\infty}\lambda_n e^{-r\lambda_n}a_n\cos(k_nx).
--   $$
--   For $0<t\le T$, suppose that each $s\mapsto d_n(s)$ is continuous on $[0,T]$ and that $|d_n(s)|\le M_d$ for every $s\in[0,T]$ and every $n\ge0$. For every $x\in\mathbb R$, the integrals over $[0,t]$ of the absolute values of the terms $e^{-(t-s)\lambda_n}d_n(s)\cos(k_nx)$ are summable in $n$. Under the same hypotheses, for every $0\le b\le t$ the sum of the modal integrals over $[0,b]$ equals the integral of the cosine heat series over that interval. No continuity or bound outside $[0,T]$ is required for these two statements.
--
--   An auxiliary scalar identity holds for real $t,\lambda$ when $A$ is differentiable on $\mathbb R$ with continuous derivative $A'$.
--   $$
--   \lambda\int_0^t e^{-(t-s)\lambda}A(s)\,ds=A(t)-e^{-t\lambda}A(0)-\int_0^t e^{-(t-s)\lambda}A'(s)\,ds.
--   $$
--   For $t>0$ and $M_d\ge0$, the sequence $\bigl(M_d\int_0^t e^{-(t-s)\lambda_n}\,ds\bigr)_{n\ge0}$ is summable. Its zero mode equals $M_dt$, and the unscaled integral is at most $1/\lambda_n$ for $n\ge1$.
--
--   For a real sequence $(b_n)_{n\ge0}$ with $\sum_{n\ge0}\lambda_n|b_n|<\infty$, both $\sum_{n\ge0}k_n|b_n|$ and $\sum_{n\ge0}|b_n|$ are finite. The cosine series $B(x)=\sum_{n\ge0}b_n\cos(k_nx)$ belongs to $C^2(\mathbb R)$. Its first spatial derivative is the sine series below, and that sine series is differentiable with derivative given by the second cosine series. In particular, the restriction of $B$ to $[0,1]$ satisfies homogeneous Neumann conditions at both endpoints.
--   $$
--   B'(x)=-\sum_{n=0}^{\infty}k_nb_n\sin(k_nx),\qquad B''(x)=-\sum_{n=0}^{\infty}\lambda_nb_n\cos(k_nx),\qquad B'(0)=B'(1)=0.
--   $$
--   The spectral Duhamel coefficients associated with the source coefficients $a_n(s)$ are defined by
--   $$
--   b_n(t)=\int_0^t e^{-(t-s)\lambda_n}a_n(s)\,ds.
--   $$
--   The time regularity condition on the source requires that each $a_n$ have a continuous time derivative, that the coefficients admit a common summable envelope $|a_n(s)|\le E_n$, and that the time derivatives admit a bound $|a_n'(s)|\le M_d$ uniform in time and mode. Under these hypotheses, $\sum_{n\ge0}\lambda_n|b_n(t)|<\infty$ for every $t>0$.
--
--   The source condition concerns only the coefficients and their time derivatives. The resulting eigenvalue-weighted summability supplies the hypothesis for twice continuous spatial differentiability of the spectral Duhamel series and for its homogeneous Neumann conditions on the closed unit interval.
-- source:
--   Chemotaxis/PDE/Interval/IntervalDuhamelClosedC2.lean, lines 85-868, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_cd.hex_4b.Def_Chemotaxis_PDE_Interval_IntervalDomainRegularityBootstrap
import Definitions.hex_50.hex_81.Def_Chemotaxis_PDE_Interval_IntervalDuhamelRegularity
import Definitions.hex_dc.hex_5d.Def_Chemotaxis_PDE_Interval_IntervalFullKernelRegularity
import Definitions.hex_80.hex_64.Def_Chemotaxis_Paper2_IntervalDomainJointTimeRegularity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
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
open MeasureTheory Filter Topology
noncomputable section
namespace Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.IntervalDomain Chemotaxis.IntervalDomainRegularityBootstrap
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.CosineSpectrum (cosineMode cosineMode_hasDerivAt)
/-- The second-spatial-derivative term-weight equals `−λₙ` times the value
term-weight: `e^{−rλₙ}·(−(nπ)²cos) = −λₙ·e^{−rλₙ}cos`.  In particular it coincides
with the per-mode *time* derivative `∂ᵣ(unitIntervalCosineHeatPointWeight · x n)`
(`unitIntervalCosineHeatPointWeight_hasDerivAt_time`), which is the spectral form of
the heat equation `∂ᵣ = ∂ₓₓ` mode by mode. -/
theorem unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul (r x : ℝ) (n : ℕ) :
    unitIntervalCosineHeatSecondPointWeight r x n =
      -(unitIntervalCosineEigenvalue n) * unitIntervalCosineHeatPointWeight r x n := by
  unfold unitIntervalCosineHeatSecondPointWeight unitIntervalCosineHeatPointWeight
    unitIntervalCosineEigenvalue unitIntervalCosineMode
  ring
/-- **Time derivative of the cosine heat value = the second-spatial-derivative
series.**  For `r > 0` and bounded coefficients, `r ↦ unitIntervalCosineHeatValue r
a x` is differentiable with derivative `unitIntervalCosineHeatSecondValue r a x`
(`= ∑'ₙ −λₙ e^{−rλₙ}cos(nπx)·aₙ`).  This is the **time half** of the spectral heat
equation; termwise `∂ᵣ(e^{−rλₙ}cos) = −λₙ e^{−rλₙ}cos`, dominated near `r` by the
`4/((r/2)²π²)·n⁻²` majorant. -/
theorem unitIntervalCosineHeatValue_hasDerivAt_time
    {r x : ℝ} (hr : 0 < r) {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    HasDerivAt (fun s : ℝ => unitIntervalCosineHeatValue s a x)
      (unitIntervalCosineHeatSecondValue r a x) r := by
  classical
  set s : Set ℝ := Set.Ioi (r / 2) with hs_def
  have hr2pos : (0 : ℝ) < r / 2 := by linarith
  have hr_mem : r ∈ s := by rw [hs_def]; exact Set.mem_Ioi.mpr (by linarith)
  -- uniform majorant on `s`, from the worst case `r/2`.
  set C : ℝ := 4 / ((r / 2) ^ 2 * Real.pi ^ 2) with hC_def
  set u : ℕ → ℝ := fun n => C * reciprocalSquareTerm n * |M| with hu_def
  have hu_summable : Summable u := by
    have := (reciprocalSquareTerm_summable.mul_left C).mul_right |M|
    simpa [hu_def, mul_assoc] using this
  -- (hf) per-mode time `HasDerivAt`.
  have hf : ∀ n : ℕ, ∀ w ∈ s,
      HasDerivAt (fun s : ℝ => unitIntervalCosineHeatPointWeight s x n * a n)
        (unitIntervalCosineHeatSecondPointWeight w x n * a n) w := by
    intro n w _hw
    have hd :=
      (Chemotaxis.Paper2.unitIntervalCosineHeatPointWeight_hasDerivAt_time x n w).mul_const (a n)
    rwa [← unitIntervalCosineHeatSecondPointWeight_eq_neg_eigenvalue_mul] at hd
  -- (hf') uniform bound on `s`.
  have hf' : ∀ n : ℕ, ∀ w ∈ s,
      ‖unitIntervalCosineHeatSecondPointWeight w x n * a n‖ ≤ u n := by
    intro n w hw
    have hwpos : 0 < w := lt_trans hr2pos (Set.mem_Ioi.mp hw)
    have hwge : r / 2 ≤ w := le_of_lt (Set.mem_Ioi.mp hw)
    have hMn : |a n| ≤ |M| := le_trans (hM n) (le_abs_self M)
    rw [Real.norm_eq_abs, abs_mul]
    have hbnd := unitIntervalCosineHeatSecondPointWeight_abs_le hwpos x n
    have hrec_nonneg : (0 : ℝ) ≤ reciprocalSquareTerm n := by
      unfold reciprocalSquareTerm; positivity
    have hCmono : 4 / (w ^ 2 * Real.pi ^ 2) ≤ C := by
      rw [hC_def]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (r / 2) ^ 2 ≤ w ^ 2 := by nlinarith [hwge, hr2pos]
      nlinarith [this, Real.pi_pos, sq_nonneg Real.pi]
    calc |unitIntervalCosineHeatSecondPointWeight w x n| * |a n|
        ≤ (4 / (w ^ 2 * Real.pi ^ 2) * reciprocalSquareTerm n) * |M| :=
          mul_le_mul hbnd hMn (abs_nonneg _)
            (mul_nonneg (by positivity) hrec_nonneg)
      _ ≤ (C * reciprocalSquareTerm n) * |M| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right hCmono hrec_nonneg
      _ = u n := by rw [hu_def]
  -- (hf0) the value series converges at `r`.
  have hf0 : Summable (fun n => unitIntervalCosineHeatPointWeight r x n * a n) := by
    apply Summable.of_norm_bounded
      (g := fun n => Real.exp (-r * unitIntervalCosineEigenvalue n) * |M|)
      ((Chemotaxis.HeatKernelGradientEstimates.unitIntervalCosineHeatTrace_single_exp_summable
        hr).mul_right |M|)
    intro n
    have hMn : |a n| ≤ |M| := le_trans (hM n) (le_abs_self M)
    rw [Real.norm_eq_abs, abs_mul]
    have hw : |unitIntervalCosineHeatPointWeight r x n| ≤
        Real.exp (-r * unitIntervalCosineEigenvalue n) := by
      unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-r * unitIntervalCosineEigenvalue n) *
              |Real.cos ((n : ℝ) * Real.pi * x)|
          ≤ Real.exp (-r * unitIntervalCosineEigenvalue n) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
        _ = Real.exp (-r * unitIntervalCosineEigenvalue n) := by ring
    exact mul_le_mul hw hMn (abs_nonneg _) (Real.exp_nonneg _)
  -- assemble via `hasDerivAt_tsum_of_isPreconnected`.
  have hmain := hasDerivAt_tsum_of_isPreconnected (u := u) (t := s)
    (g := fun n w => unitIntervalCosineHeatPointWeight w x n * a n)
    (g' := fun n w => unitIntervalCosineHeatSecondPointWeight w x n * a n)
    hu_summable isOpen_Ioi (convex_Ioi _).isPreconnected hf hf'
    hr_mem hf0 hr_mem
  simpa [unitIntervalCosineHeatValue, unitIntervalCosineHeatSecondValue] using hmain
/-- **Second spatial derivative of the cosine heat value = the second-derivative
series.**  `∂ₓₓ(unitIntervalCosineHeatValue r a)(x) = unitIntervalCosineHeatSecondValue
r a x`.  Composes the two existing first-derivative identities (`deriv value =
gradientValue`, `deriv gradientValue = secondValue`). -/
theorem unitIntervalCosineHeatValue_spatial_second_deriv
    {r x : ℝ} (hr : 0 < r) {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |a n| ≤ M) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => unitIntervalCosineHeatValue r a z) y) x =
      unitIntervalCosineHeatSecondValue r a x := by
  have hderiv_eq :
      (fun y : ℝ => deriv (fun z : ℝ => unitIntervalCosineHeatValue r a z) y)
        = fun y : ℝ => unitIntervalCosineHeatGradientValue r a y := by
    funext y; exact unitIntervalCosineHeatValue_deriv_eq_gradientValue hr hM y
  rw [hderiv_eq]
  exact unitIntervalCosineHeatGradientValue_deriv hr hM x
/-- **Horizon-bounded variant of `duhamelMode_integralNorm_summable`.**  Same
conclusion, but the bound and continuity of `adot` are required only on `[0, T]`
(with `t ≤ T`).  The integrals live on `[0, t] ⊆ [0, T]`, so `ContinuousOn`
restricted to subintervals supplies all integrability facts. -/
theorem duhamelMode_integralNorm_summable_on
    {t x T : ℝ} {adot : ℝ → ℕ → ℝ} {Mdot : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hbound' : ∀ s, 0 ≤ s → s ≤ T → ∀ n, |adot s n| ≤ Mdot)
    (hadotcont : ∀ n, ContinuousOn (fun s : ℝ => adot s n) (Set.Icc 0 T)) :
    Summable (fun n => ∫ s in (0:ℝ)..t,
      ‖unitIntervalCosineHeatPointWeight (t - s) x n * adot s n‖) := by
  have hMdotnn : 0 ≤ Mdot := le_trans (abs_nonneg _) (hbound' 0 le_rfl (le_trans ht.le htT) 0)
  have hsub_t : Set.uIcc (0:ℝ) t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.le]; exact Set.Icc_subset_Icc le_rfl htT
  set E : ℕ → ℝ := fun n => ∫ s in (0:ℝ)..t,
    Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) with hE_def
  have hEnn : ∀ n, 0 ≤ E n := by
    intro n
    apply intervalIntegral.integral_nonneg (le_of_lt ht)
    intro s _; exact (Real.exp_nonneg _)
  have hcn_le : ∀ n, (∫ s in (0:ℝ)..t,
      ‖unitIntervalCosineHeatPointWeight (t - s) x n * adot s n‖) ≤ Mdot * E n := by
    intro n
    have hkernel : Continuous
        (fun s : ℝ => unitIntervalCosineHeatPointWeight (t - s) x n) := by
      unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode; fun_prop
    have hII1 : IntervalIntegrable
        (fun s => ‖unitIntervalCosineHeatPointWeight (t - s) x n * adot s n‖) volume 0 t :=
      ((((hkernel.continuousOn.mul ((hadotcont n).mono hsub_t)).norm)).intervalIntegrable)
    have hII2 : IntervalIntegrable
        (fun s => Mdot * Real.exp (-(t - s) * unitIntervalCosineEigenvalue n)) volume 0 t := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [hE_def, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (le_of_lt ht) hII1 hII2
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hpw : |unitIntervalCosineHeatPointWeight (t - s) x n|
        ≤ Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
      unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) *
              |Real.cos ((n : ℝ) * Real.pi * x)|
          ≤ Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
        _ = Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by ring
    calc |unitIntervalCosineHeatPointWeight (t - s) x n| * |adot s n|
        ≤ Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * Mdot :=
          mul_le_mul hpw (hbound' s hs.1 (le_trans hs.2 htT) n) (abs_nonneg _) (Real.exp_nonneg _)
      _ = Mdot * Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by ring
  have hmaj : Summable (fun n => Mdot * E n) := by
    have hgsum : Summable
        (fun n : ℕ => Mdot * (1 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
      have hp2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
        have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 this
      exact hp2.mul_left (Mdot * (1 / Real.pi ^ 2))
    have htail : Summable (fun n => Mdot * E (n + 1)) := by
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg hMdotnn (hEnn (n + 1))) (fun n => ?_) hgsum
      have hlam_pos : 0 < unitIntervalCosineEigenvalue (n + 1) := by
        unfold unitIntervalCosineEigenvalue
        have : (0:ℝ) < ((n : ℝ) + 1) := by positivity
        positivity
      have hgain := Chemotaxis.IntervalDuhamelRegularity.parabolicGain_le_one (lam
        := unitIntervalCosineEigenvalue (n + 1))
        (t := t) hlam_pos.le ht.le
      have hElt : E (n + 1) ≤ 1 / unitIntervalCosineEigenvalue (n + 1) := by
        rw [le_div_iff₀ hlam_pos]
        calc E (n + 1) * unitIntervalCosineEigenvalue (n + 1)
            = unitIntervalCosineEigenvalue (n + 1) * E (n + 1) := by ring
          _ ≤ 1 := hgain
      have hlam_eq : unitIntervalCosineEigenvalue (n + 1)
          = ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
        unfold unitIntervalCosineEigenvalue; push_cast; ring
      calc Mdot * E (n + 1) ≤ Mdot * (1 / unitIntervalCosineEigenvalue (n + 1)) :=
            mul_le_mul_of_nonneg_left hElt hMdotnn
        _ = Mdot * (1 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
            rw [hlam_eq]; field_simp; try ring
    exact (summable_nat_add_iff (f := fun n => Mdot * E n) 1).mp htail
  exact Summable.of_nonneg_of_le
    (fun n => intervalIntegral.integral_nonneg (le_of_lt ht) (fun s _ => norm_nonneg _))
    hcn_le hmaj
/-- **Horizon-bounded variant of `duhamelValue_adot_eq_tsum`.**  The `∑∫ = ∫∑`
swap on `[0, b]` (`0 ≤ b ≤ t ≤ T`), with the bound and continuity of `adot`
required only on `[0, T]`. -/
theorem duhamelValue_adot_eq_tsum_on
    {t x T : ℝ} {adot : ℝ → ℕ → ℝ} {Mdot : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hbound' : ∀ s, 0 ≤ s → s ≤ T → ∀ n, |adot s n| ≤ Mdot)
    (hadotcont : ∀ n, ContinuousOn (fun s : ℝ => adot s n) (Set.Icc 0 T))
    {b : ℝ} (hb0 : 0 ≤ b) (hbt : b ≤ t) :
    (∫ s in (0:ℝ)..b, unitIntervalCosineHeatValue (t - s) (adot s) x)
      = ∑' n, ∫ s in (0:ℝ)..b,
        unitIntervalCosineHeatPointWeight (t - s) x n * adot s n := by
  have hsub_b : Set.uIcc (0:ℝ) b ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le hb0]; exact Set.Icc_subset_Icc le_rfl (le_trans hbt htT)
  have hsub_t : Set.uIcc (0:ℝ) t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.le]; exact Set.Icc_subset_Icc le_rfl htT
  have hfcontOn : ∀ n, ContinuousOn
      (fun s : ℝ => unitIntervalCosineHeatPointWeight (t - s) x n * adot s n) (Set.Icc 0 T) := by
    intro n
    have hk : Continuous (fun s : ℝ => unitIntervalCosineHeatPointWeight (t - s) x n) := by
      unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode; fun_prop
    exact hk.continuousOn.mul (hadotcont n)
  have hint : ∀ n, Integrable
      (fun s => unitIntervalCosineHeatPointWeight (t - s) x n * adot s n)
      (volume.restrict (Set.Ioc 0 b)) :=
    fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).1
      (((hfcontOn n).mono hsub_b).intervalIntegrable)
  have hsum : Summable (fun n => ∫ s,
      ‖unitIntervalCosineHeatPointWeight (t - s) x n * adot s n‖
      ∂(volume.restrict (Set.Ioc 0 b))) := by
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun s => norm_nonneg _)) (fun n => ?_)
      (duhamelMode_integralNorm_summable_on (x := x) ht htT hbound' hadotcont)
    rw [← intervalIntegral.integral_of_le hb0]
    refine intervalIntegral.integral_mono_interval (le_refl 0) hb0 hbt ?_ ?_
    · filter_upwards with s using norm_nonneg _
    · exact (((hfcontOn n).mono hsub_t).norm).intervalIntegrable
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  calc (∫ s in (0:ℝ)..b, unitIntervalCosineHeatValue (t - s) (adot s) x)
      = ∫ s in Set.Ioc 0 b, unitIntervalCosineHeatValue (t - s) (adot s) x :=
        intervalIntegral.integral_of_le hb0
    _ = ∫ s in Set.Ioc 0 b,
          ∑' n, unitIntervalCosineHeatPointWeight (t - s) x n * adot s n := rfl
    _ = ∑' n, ∫ s in Set.Ioc 0 b,
          unitIntervalCosineHeatPointWeight (t - s) x n * adot s n := hswap.symm
    _ = ∑' n, ∫ s in (0:ℝ)..b,
          unitIntervalCosineHeatPointWeight (t - s) x n * adot s n := by
        exact tsum_congr (fun n => (intervalIntegral.integral_of_le hb0).symm)
/-- **Per-mode time integration by parts.**  For a `C¹`-in-time coefficient
`a` (with derivative `adot`), `λ·∫₀ᵗ e^{−(t−s)λ} a(s) ds = a(t) − e^{−tλ} a(0) −
∫₀ᵗ e^{−(t−s)λ} a′(s) ds`.  (`∫₀ᵗ w′ = w(t)−w(0)` for `w(s)=a(s)e^{−(t−s)λ}`;
`d/ds e^{−(t−s)λ} = λ e^{−(t−s)λ}`.) -/
theorem duhamelCoeff_eigenvalue_mul
    {t lam : ℝ} {a adot : ℝ → ℝ}
    (hda : ∀ s, HasDerivAt a (adot s) s) (hadotcont : Continuous adot) :
    lam * (∫ s in (0:ℝ)..t, Real.exp (-(t - s) * lam) * a s)
      = a t - Real.exp (-t * lam) * a 0
        - ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * lam) * adot s := by
  have hacont : Continuous a :=
    continuous_iff_continuousAt.2 (fun s => (hda s).continuousAt)
  -- `w s = a s · e^{−(t−s)λ}`, `w′ s = adot s · e^{−(t−s)λ} + a s · (λ e^{−(t−s)λ})`.
  have hexp : ∀ s, HasDerivAt (fun s : ℝ => Real.exp (-(t - s) * lam))
      (lam * Real.exp (-(t - s) * lam)) s := by
    intro s
    have harg : HasDerivAt (fun s : ℝ => -(t - s) * lam) lam s := by
      have h1 : HasDerivAt (fun s : ℝ => -(t - s)) 1 s := by
        have : HasDerivAt (fun s : ℝ => s - t) 1 s := by
          simpa using (hasDerivAt_id s).sub_const t
        refine this.congr_of_eventuallyEq ?_
        filter_upwards with y using by ring
      simpa using h1.mul_const lam
    simpa [mul_comm] using harg.exp
  have hw : ∀ s, HasDerivAt (fun s : ℝ => a s * Real.exp (-(t - s) * lam))
      (adot s * Real.exp (-(t - s) * lam)
        + a s * (lam * Real.exp (-(t - s) * lam))) s :=
    fun s => (hda s).mul (hexp s)
  have hcont' : Continuous (fun s : ℝ => adot s * Real.exp (-(t - s) * lam)
      + a s * (lam * Real.exp (-(t - s) * lam))) := by
    have he : Continuous (fun s : ℝ => Real.exp (-(t - s) * lam)) := by fun_prop
    exact (hadotcont.mul he).add (hacont.mul (continuous_const.mul he))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hw s)
    (hcont'.intervalIntegrable 0 t)
  -- evaluate boundary: `w t = a t`, `w 0 = a 0 · e^{−tλ}`.
  have hwt : a t * Real.exp (-(t - t) * lam) = a t := by simp
  have hw0 : a 0 * Real.exp (-(t - 0) * lam) = Real.exp (-t * lam) * a 0 := by
    rw [show -(t - 0) * lam = -t * lam by ring]; ring
  rw [hwt, hw0] at hFTC
  -- split the integral on the LHS of hFTC.
  have hi1 : IntervalIntegrable
      (fun s => adot s * Real.exp (-(t - s) * lam)) volume 0 t := by
    have he : Continuous (fun s : ℝ => Real.exp (-(t - s) * lam)) := by fun_prop
    exact (hadotcont.mul he).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable
      (fun s => a s * (lam * Real.exp (-(t - s) * lam))) volume 0 t := by
    have he : Continuous (fun s : ℝ => Real.exp (-(t - s) * lam)) := by fun_prop
    exact (hacont.mul (continuous_const.mul he)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hi1 hi2] at hFTC
  -- `∫ a·(λ·e) = λ·∫ a·e = λ·∫ e·a` ; `∫ adot·e = ∫ e·adot`.
  have he1 : (∫ s in (0:ℝ)..t, a s * (lam * Real.exp (-(t - s) * lam)))
      = lam * ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * lam) * a s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => by ring)
  have he2 : (∫ s in (0:ℝ)..t, adot s * Real.exp (-(t - s) * lam))
      = ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * lam) * adot s :=
    intervalIntegral.integral_congr (fun s _ => by ring)
  rw [he1, he2] at hFTC
  linarith [hFTC]
/-- From `∑λₙ|bₙ| < ∞`: `∑(nπ)|bₙ| < ∞` and `∑|bₙ| < ∞` (since `nπ ≤ (nπ)² = λₙ` for
`n ≥ 1`). -/
theorem cosineCoeff_summable_of_eigenvalue_summable {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) :
    Summable (fun n : ℕ => ((n : ℝ) * Real.pi) * |b n|) ∧ Summable (fun n => |b n|) := by
  -- `nπ|bₙ| ≤ λₙ|bₙ|` for ALL `n` (n=0: both 0; n≥1: nπ ≤ (nπ)²).
  have hfreq : Summable (fun n : ℕ => ((n : ℝ) * Real.pi) * |b n|) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb
    have hle : ((n : ℝ) * Real.pi) ≤ unitIntervalCosineEigenvalue n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp [unitIntervalCosineEigenvalue]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        have hnpi : (1 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith [Real.two_le_pi, hn1]
        unfold unitIntervalCosineEigenvalue; nlinarith [hnpi]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  refine ⟨hfreq, ?_⟩
  -- `|bₙ|`: drop `n=0`, then `|b(n+1)| ≤ (n+1)π·|b(n+1)|`.
  have htail : Summable (fun n => |b (n + 1)|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      ((summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) * Real.pi) * |b n|) 1).2 hfreq)
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.pi := by
      rw [hcast]; nlinarith [Real.two_le_pi, (by positivity : (0:ℝ) ≤ (n : ℝ))]
    nlinarith [abs_nonneg (b (n + 1)), hge]
  exact (summable_nat_add_iff (f := fun n => |b n|) 1).1 htail
/-- **Gradient `HasDerivAt` of the cosine series.**  Termwise differentiation:
`∂ₓ ∑'ₙ bₙ cos(nπx) = ∑'ₙ bₙ·(−nπ·sin(nπx))`, uniformly majorised by `(nπ)|bₙ|`. -/
theorem cosineCoeffSeries_grad_hasDerivAt {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) (y : ℝ) :
    HasDerivAt (fun x => ∑' n, b n * cosineMode n x)
      (∑' n, b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * y))) y := by
  obtain ⟨hfreq, hval⟩ := cosineCoeff_summable_of_eigenvalue_summable hb
  have hGbound : ∀ (n : ℕ) (z : ℝ),
      ‖b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * z))‖
        ≤ ((n : ℝ) * Real.pi) * |b n| := by
    intro n z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    calc |b n| * (|(n : ℝ) * Real.pi| * |Real.sin ((n : ℝ) * Real.pi * z)|)
        ≤ |b n| * (((n : ℝ) * Real.pi) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_sin_le_one _
      _ = ((n : ℝ) * Real.pi) * |b n| := by ring
  have hvalsum : Summable (fun n => b n * cosineMode n y) := by
    refine Summable.of_norm_bounded hval (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |b n| * |cosineMode n y| ≤ |b n| * 1 :=
          mul_le_mul_of_nonneg_left (by unfold cosineMode; exact Real.abs_cos_le_one _)
            (abs_nonneg _)
      _ = |b n| := mul_one _
  have hterm1 : ∀ (n : ℕ) (z : ℝ),
      HasDerivAt (fun x => b n * cosineMode n x)
        (b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * z))) z := by
    intro n z
    exact (cosineMode_hasDerivAt n z).const_mul (b n)
  exact hasDerivAt_tsum (𝕜 := ℝ)
    (u := fun n : ℕ => ((n : ℝ) * Real.pi) * |b n|)
    hfreq hterm1 hGbound hvalsum y
/-- **Second-gradient `HasDerivAt` of the cosine series.**  Termwise differentiation of
the gradient series: `∂ₓ ∑'ₙ bₙ(−nπ sin(nπx)) = ∑'ₙ bₙ·(−(nπ)²·cos(nπx))`, majorised
by `λₙ|bₙ|`. -/
theorem cosineCoeffSeries_grad2_hasDerivAt {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) (y : ℝ) :
    HasDerivAt
      (fun x => ∑' n, b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x)))
      (∑' n, b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * y))) y := by
  obtain ⟨hfreq, hval⟩ := cosineCoeff_summable_of_eigenvalue_summable hb
  have hGbound : ∀ (n : ℕ) (z : ℝ),
      ‖b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * z))‖
        ≤ ((n : ℝ) * Real.pi) * |b n| := by
    intro n z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    calc |b n| * (|(n : ℝ) * Real.pi| * |Real.sin ((n : ℝ) * Real.pi * z)|)
        ≤ |b n| * (((n : ℝ) * Real.pi) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_sin_le_one _
      _ = ((n : ℝ) * Real.pi) * |b n| := by ring
  have hHbound : ∀ (n : ℕ) (z : ℝ),
      ‖b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * z))‖
        ≤ unitIntervalCosineEigenvalue n * |b n| := by
    intro n z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have hlam : unitIntervalCosineEigenvalue n = ((n : ℝ) * Real.pi) ^ 2 := by
      unfold unitIntervalCosineEigenvalue; ring
    rw [hlam]
    calc |b n| * (|((n : ℝ) * Real.pi) ^ 2| * |Real.cos ((n : ℝ) * Real.pi * z)|)
        ≤ |b n| * ((((n : ℝ) * Real.pi) ^ 2) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_cos_le_one _
      _ = ((n : ℝ) * Real.pi) ^ 2 * |b n| := by ring
  have hGsum : Summable
      (fun n => b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * y))) :=
    Summable.of_norm_bounded hfreq (fun n => hGbound n y)
  have hterm2 : ∀ (n : ℕ) (z : ℝ),
      HasDerivAt
        (fun x => b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x)))
        (b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * z))) z := by
    intro n z
    have hsin : HasDerivAt (fun x : ℝ => Real.sin ((n : ℝ) * Real.pi * x))
        ((n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * z)) z := by
      have := (Real.hasDerivAt_sin ((n : ℝ) * Real.pi * z)).comp z
        ((hasDerivAt_id z).const_mul ((n : ℝ) * Real.pi))
      convert this using 1 <;> (try rfl)
      ring
    have := (hsin.const_mul (-((n : ℝ) * Real.pi))).const_mul (b n)
    convert this using 1 <;> (try rfl)
    ring
  exact hasDerivAt_tsum (𝕜 := ℝ)
    (u := fun n => unitIntervalCosineEigenvalue n * |b n|)
    hb hterm2 hHbound hGsum y
/-- **General cosine-series `C²`.**  `x ↦ ∑'ₙ bₙ cos(nπx)` is `ContDiff ℝ 2` when
`∑'ₙ λₙ|bₙ| < ∞`.  Two-fold termwise differentiation
(`cosineCoeffSeries_grad_hasDerivAt`, `cosineCoeffSeries_grad2_hasDerivAt`) with the
second series continuous (`continuous_tsum`, majorant `λₙ|bₙ|`). -/
theorem cosineCoeffSeries_contDiff_two {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) :
    ContDiff ℝ 2 (fun x => ∑' n, b n * cosineMode n x) := by
  have hHcont : Continuous
      (fun y => ∑' n, b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * y))) := by
    refine continuous_tsum (fun n => by fun_prop) hb (fun n y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have hlam : unitIntervalCosineEigenvalue n = ((n : ℝ) * Real.pi) ^ 2 := by
      unfold unitIntervalCosineEigenvalue; ring
    rw [hlam]
    calc |b n| * (|((n : ℝ) * Real.pi) ^ 2| * |Real.cos ((n : ℝ) * Real.pi * y)|)
        ≤ |b n| * ((((n : ℝ) * Real.pi) ^ 2) * 1) := by
          gcongr
          · rw [abs_of_nonneg (by positivity)]
          · exact Real.abs_cos_le_one _
      _ = ((n : ℝ) * Real.pi) ^ 2 * |b n| := by ring
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y => (cosineCoeffSeries_grad_hasDerivAt hb y).differentiableAt, by simp, ?_⟩
  have he1 : deriv (fun x => ∑' n, b n * cosineMode n x)
      = fun y => ∑' n, b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * y)) := by
    funext y; exact (cosineCoeffSeries_grad_hasDerivAt hb y).deriv
  rw [he1, contDiff_one_iff_deriv]
  refine ⟨fun y => (cosineCoeffSeries_grad2_hasDerivAt hb y).differentiableAt, ?_⟩
  have he2 : deriv
      (fun x => ∑' n, b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * x)))
      = fun y => ∑' n, b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * y)) := by
    funext y; exact (cosineCoeffSeries_grad2_hasDerivAt hb y).deriv
  rw [he2]; exact hHcont
/-- **Spectral second derivative.**  `∂ₓₓ ∑'ₙ bₙ cos(nπx) = ∑'ₙ bₙ·(−(nπ)²cos(nπx))`
`= −∑'ₙ λₙ bₙ cos(nπx)`. -/
theorem cosineCoeffSeries_deriv2_eq {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) (y : ℝ) :
    deriv (deriv (fun x => ∑' n, b n * cosineMode n x)) y
      = ∑' n, b n * (-(((n : ℝ) * Real.pi) ^ 2) * Real.cos ((n : ℝ) * Real.pi * y)) := by
  have he1 : deriv (fun x => ∑' n, b n * cosineMode n x)
      = fun z => ∑' n, b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * z)) := by
    funext z; exact (cosineCoeffSeries_grad_hasDerivAt hb z).deriv
  rw [he1]; exact (cosineCoeffSeries_grad2_hasDerivAt hb y).deriv
/-- **Neumann at the left endpoint.**  `∂ₓ ∑'ₙ bₙ cos(nπx)` vanishes at `x = 0`
(each term carries `sin(nπ·0) = 0`). -/
theorem cosineCoeffSeries_deriv_at_zero {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) :
    deriv (fun x => ∑' n, b n * cosineMode n x) 0 = 0 := by
  rw [(cosineCoeffSeries_grad_hasDerivAt hb 0).deriv]
  have : (fun n => b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * 0)))
      = fun _ : ℕ => (0 : ℝ) := by
    funext n; simp
  rw [this, tsum_zero]
/-- **Neumann at the right endpoint.**  `∂ₓ ∑'ₙ bₙ cos(nπx)` vanishes at `x = 1`
(each term carries `sin(nπ·1) = sin(nπ) = 0`). -/
theorem cosineCoeffSeries_deriv_at_one {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|)) :
    deriv (fun x => ∑' n, b n * cosineMode n x) 1 = 0 := by
  rw [(cosineCoeffSeries_grad_hasDerivAt hb 1).deriv]
  have : (fun n => b n * (-((n : ℝ) * Real.pi) * Real.sin ((n : ℝ) * Real.pi * 1)))
      = fun _ : ℕ => (0 : ℝ) := by
    funext n
    rw [mul_one, Real.sin_nat_mul_pi]
    ring
  rw [this, tsum_zero]
/-- **Parabolic-gain integral summability.**  `∑'ₙ Mdot·∫₀ᵗ e^{−(t−s)λₙ} ds < ∞`:
the `n=0` term is `Mdot·t`, and for `n ≥ 1` the gain integral is `≤ 1/λₙ = 1/(π²(n+1)²)`,
a `p=2` series.  (Extracted from the `∂ₛg`-integral majorant.) -/
theorem duhamelGainIntegral_summable {t Mdot : ℝ} (ht : 0 < t) (hMdotnn : 0 ≤ Mdot) :
    Summable (fun n => Mdot * ∫ s in (0:ℝ)..t,
      Real.exp (-(t - s) * unitIntervalCosineEigenvalue n)) := by
  set E : ℕ → ℝ := fun n => ∫ s in (0:ℝ)..t,
    Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) with hE_def
  have hEnn : ∀ n, 0 ≤ E n := by
    intro n
    apply intervalIntegral.integral_nonneg (le_of_lt ht)
    intro s _; exact Real.exp_nonneg _
  have hgsum : Summable (fun n : ℕ => Mdot * (1 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have hp2 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 this
    exact hp2.mul_left (Mdot * (1 / Real.pi ^ 2))
  have htail : Summable (fun n => Mdot * E (n + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg hMdotnn (hEnn (n + 1))) (fun n => ?_) hgsum
    have hlam_pos : 0 < unitIntervalCosineEigenvalue (n + 1) := by
      unfold unitIntervalCosineEigenvalue
      have : (0:ℝ) < ((n : ℝ) + 1) := by positivity
      positivity
    have hgain := Chemotaxis.IntervalDuhamelRegularity.parabolicGain_le_one
      (lam := unitIntervalCosineEigenvalue (n + 1)) (t := t) hlam_pos.le ht.le
    have hElt : E (n + 1) ≤ 1 / unitIntervalCosineEigenvalue (n + 1) := by
      rw [le_div_iff₀ hlam_pos]
      calc E (n + 1) * unitIntervalCosineEigenvalue (n + 1)
          = unitIntervalCosineEigenvalue (n + 1) * E (n + 1) := by ring
        _ ≤ 1 := hgain
    have hlam_eq : unitIntervalCosineEigenvalue (n + 1)
        = ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by
      unfold unitIntervalCosineEigenvalue; push_cast; ring
    calc Mdot * E (n + 1) ≤ Mdot * (1 / unitIntervalCosineEigenvalue (n + 1)) :=
          mul_le_mul_of_nonneg_left hElt hMdotnn
      _ = Mdot * (1 / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
          rw [hlam_eq]; field_simp; try ring
  exact (summable_nat_add_iff (f := fun n => Mdot * E n) 1).mp htail
/-- **Spectral Duhamel coefficient.**  `bₙ(t) = ∫₀ᵗ e^{−(t−s)λₙ} ĝₙ(s) ds`, the `n`-th
cosine coefficient of the Duhamel term `D(t)(x) = ∫₀ᵗ S(t−s)g(s)(x) ds`. -/
noncomputable def duhamelSpectralCoeff (a : ℝ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..t, Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * a s n
/-- **Time-`C¹` source regularity** for the spectral Duhamel term.  The cosine
coefficients `s ↦ a s n` are `C¹` in time (`hderiv`, derivative `adot` continuous in
`s`), uniformly summable (`envelope`, an ℓ¹ majorant), with a uniform bound on the time
derivative (`derivBound`).  This is the honest source hypothesis; the `C²` of the term
is the *conclusion*, not packed in here. -/
structure DuhamelSourceTimeC1 (a : ℝ → ℕ → ℝ) where
  /-- Time derivative of the `n`-th coefficient. -/
  adot : ℝ → ℕ → ℝ
  /-- Each coefficient is `C¹` in time with derivative `adot`. -/
  hderiv : ∀ s n, HasDerivAt (fun r => a r n) (adot s n) s
  /-- The derivative coefficients are continuous in time. -/
  hadotcont : ∀ n, Continuous (fun s : ℝ => adot s n)
  /-- ℓ¹ envelope dominating the coefficients uniformly in time. -/
  envelope : ℕ → ℝ
  /-- The envelope is summable. -/
  henv_summable : Summable envelope
  /-- The coefficients are dominated by the envelope for non-negative time. -/
  henv_bound : ∀ s, 0 ≤ s → ∀ n, |a s n| ≤ envelope n
  /-- Uniform bound on the time derivative. -/
  derivBound : ℝ
  /-- The derivative is uniformly bounded for non-negative time. -/
  hderivBound : ∀ s, 0 ≤ s → ∀ n, |adot s n| ≤ derivBound
/-- **(S) Eigenvalue-weighted coefficient summability.**  `∑'ₙ λₙ|bₙ(t)| < ∞`.  Per-mode
time IBP (`duhamelCoeff_eigenvalue_mul`) gives
`λₙ bₙ = ĝₙ(t) − e^{−tλₙ}ĝₙ(0) − ∫₀ᵗ e^{−(t−s)λₙ}ĝₙ′(s) ds`, so
`λₙ|bₙ| ≤ 2·envₙ + Ṁ·∫₀ᵗe^{−(t−s)λₙ}` — ℓ¹ envelope plus the summable parabolic gain. -/
theorem duhamelSpectralCoeff_eigenvalue_summable {t : ℝ} {a : ℝ → ℕ → ℝ}
    (src : DuhamelSourceTimeC1 a) (ht : 0 < t) :
    Summable (fun n => unitIntervalCosineEigenvalue n * |duhamelSpectralCoeff a t n|) := by
  have hnn : ∀ n, 0 ≤ src.envelope n := fun n => le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl n)
  have hdbnn : 0 ≤ src.derivBound := le_trans (abs_nonneg _) (src.hderivBound 0 le_rfl 0)
  have hM : Summable (fun n => 2 * src.envelope n
      + src.derivBound * ∫ s in (0:ℝ)..t,
          Real.exp (-(t - s) * unitIntervalCosineEigenvalue n)) :=
    (src.henv_summable.mul_left 2).add (duhamelGainIntegral_summable ht hdbnn)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg ?_ (abs_nonneg _)) (fun n => ?_) hM
  · unfold unitIntervalCosineEigenvalue; positivity
  · have hlamnn : (0:ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    have hkey := duhamelCoeff_eigenvalue_mul (t := t) (lam := unitIntervalCosineEigenvalue n)
      (a := fun s => a s n) (adot := fun s => src.adot s n)
      (fun s => src.hderiv s n) (src.hadotcont n)
    have hconv : unitIntervalCosineEigenvalue n * |duhamelSpectralCoeff a t n|
        = |a t n - Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n
            - ∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n| := by
      have key := congrArg abs hkey
      rw [abs_mul, abs_of_nonneg hlamnn] at key
      exact key
    rw [hconv]
    -- triangle + per-term bounds
    have hb1 : |a t n| ≤ src.envelope n := src.henv_bound t ht.le n
    have hexp_le : Real.exp (-t * unitIntervalCosineEigenvalue n) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ t * unitIntervalCosineEigenvalue n := mul_nonneg ht.le hlamnn
      linarith
    have hb2 : |Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n| ≤ src.envelope n := by
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-t * unitIntervalCosineEigenvalue n) * |a 0 n|
          ≤ 1 * |a 0 n| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |a 0 n| := one_mul _
        _ ≤ src.envelope n := src.henv_bound 0 le_rfl n
    have hI_bound : |∫ s in (0:ℝ)..t,
          Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n|
        ≤ src.derivBound * ∫ s in (0:ℝ)..t,
            Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
      have hkernel : Continuous
          (fun s : ℝ => Real.exp (-(t - s) * unitIntervalCosineEigenvalue n)) := by fun_prop
      have hII1 : IntervalIntegrable
          (fun s => Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n)
          volume 0 t := (hkernel.mul (src.hadotcont n)).intervalIntegrable 0 t
      calc |∫ s in (0:ℝ)..t,
              Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n|
          = ‖∫ s in (0:ℝ)..t,
              Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (0:ℝ)..t,
              ‖Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.le
        _ ≤ ∫ s in (0:ℝ)..t,
              src.derivBound * Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
            apply intervalIntegral.integral_mono_on ht.le hII1.norm
              (by apply Continuous.intervalIntegrable; fun_prop)
            intro s hs
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
              mul_comm src.derivBound]
            exact mul_le_mul_of_nonneg_left (src.hderivBound s hs.1 n) (Real.exp_nonneg _)
        _ = src.derivBound * ∫ s in (0:ℝ)..t,
              Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
            rw [intervalIntegral.integral_const_mul]
    calc |a t n - Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n
            - ∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n|
        ≤ |a t n - Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n|
            + |∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n| := by
          have := abs_add_le (a t n - Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n)
            (-(∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n))
          simpa [sub_eq_add_neg, abs_neg] using this
      _ ≤ (|a t n| + |Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n|)
            + |∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) * src.adot s n| := by
          gcongr
          have := abs_add_le (a t n)
            (-(Real.exp (-t * unitIntervalCosineEigenvalue n) * a 0 n))
          simpa [sub_eq_add_neg, abs_neg] using this
      _ ≤ (src.envelope n + src.envelope n)
            + src.derivBound * ∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by
          gcongr
      _ = 2 * src.envelope n
            + src.derivBound * ∫ s in (0:ℝ)..t,
                Real.exp (-(t - s) * unitIntervalCosineEigenvalue n) := by ring
end Chemotaxis.IntervalDuhamelClosedC2
end
end


