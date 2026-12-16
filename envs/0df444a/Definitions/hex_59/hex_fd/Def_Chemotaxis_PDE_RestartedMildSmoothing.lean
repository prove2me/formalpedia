-- Prove2me | Definitions.hex_59.hex_fd.Def_Chemotaxis_PDE_RestartedMildSmoothing
-- name    : Chemotaxis_PDE_RestartedMildSmoothing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:18.910725+00:00
-- url     : https://prove2.me/theorems/59fdd31f-7f42-590e-903e-2045205f5464
-- title:
--   Analytic semigroup smoothing and a continuous prefix bootstrap
-- statement:
--   For real parameters $C$, $\theta$, and $\nu$, define the smoothing majorant $K$ on $\mathbb R$ and the associated mass expression $M$ by
--   $$
--   K(r)=C(1+r^{-\theta})e^{-\nu r},\qquad M=C\left(\frac{1}{\nu}+\nu^{\theta-1}\Gamma(1-\theta)\right).
--   $$
--   The auxiliary integrability facts use Lebesgue measure. If $\theta<1$, the real power $r^{-\theta}$ is integrable between any two finite real endpoints, regardless of their order. For every $T\ge 0$ in this range,
--   $$
--   \int_0^T r^{-\theta}\,dr=\frac{T^{1-\theta}}{1-\theta}.
--   $$
--   If $0<\theta<1$ and $\nu>0$, the exponentially weighted singular factor is integrable on $(0,\infty)$ and satisfies
--   $$
--   \int_{(0,\infty)} r^{-\theta}e^{-\nu r}\,dr=\nu^{\theta-1}\Gamma(1-\theta).
--   $$
--   Under these same restrictions, $K$ is integrable on $[0,T]$ for every $T\ge 0$ and every real $C$. If additionally $C\ge 0$, then for every $T\ge 0$,
--   $$
--   \int_0^T K(r)\,dr\le M.
--   $$
--   The continuous bootstrap concerns a continuous function $f$ from $\mathbb R$ to $\mathbb R$, a time horizon $T\ge 0$, and a radius $q>0$ with $f(0)\le q/2$. Suppose that for every $r\in[0,T]$, the bound $f(s)\le q$ for all $s\in[0,r]$ implies $f(s)\le q/2$ for all $s\in[0,r]$. Then
--   $$
--   f(t)\le q/2\qquad\text{for every }t\in[0,T].
--   $$
--
--   The kernel estimates give a bound on the time integral of the smoothing majorant that is independent of the length of the time window when the semigroup gap is positive. The bootstrap turns a conditional improvement on each initial time interval into a bound on the entire time interval.
-- source:
--   Chemotaxis/PDE/RestartedMildSmoothing.lean, lines 29-282, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.MetricSpace.Contracting

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.PDE
open MeasureTheory Set
noncomputable section
/-- The standard analytic-semigroup smoothing majorant. -/
def restartedSmoothingKernel (C theta nu r : ℝ) : ℝ :=
  C * (1 + r ^ (-theta)) * Real.exp (-nu * r)
/-- Uniform infinite-window mass when the semigroup has a positive gap. -/
def restartedKernelMassPositive (C theta nu : ℝ) : ℝ :=
  C * (1 / nu + nu ^ (theta - 1) * Real.Gamma (1 - theta))
/-- The order-`theta` singularity is integrable on every finite time window
exactly in the range used by the two applications, `theta < 1`. -/
theorem rpow_neg_intervalIntegrable
    {theta a b : ℝ} (htheta : theta < 1) :
    IntervalIntegrable (fun r : ℝ => r ^ (-theta)) volume a b := by
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
/-- Exact finite-window integral of the singular factor. -/
theorem integral_rpow_neg
    {theta T : ℝ} (htheta : theta < 1) (_hT : 0 ≤ T) :
    (∫ r in (0 : ℝ)..T, r ^ (-theta)) =
      T ^ (1 - theta) / (1 - theta) := by
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -theta))]
  have hne : (1 - theta : ℝ) ≠ 0 := by linarith
  rw [show -theta + 1 = 1 - theta by ring,
    Real.zero_rpow hne, sub_zero]
/-- Integrability on the positive half-line of the singular exponential
factor. -/
theorem rpow_neg_mul_exp_integrableOn_Ioi
    {theta nu : ℝ} (_htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hnu : 0 < nu) :
    IntegrableOn (fun r : ℝ => r ^ (-theta) * Real.exp (-nu * r))
      (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := -theta) (b := nu)
    (by linarith) (by norm_num) hnu
  simpa only [Real.rpow_one, neg_mul] using h
/-- Gamma evaluation of the singular exponential mass. -/
theorem integral_rpow_neg_mul_exp_Ioi
    {theta nu : ℝ} (_htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hnu : 0 < nu) :
    (∫ r in Set.Ioi (0 : ℝ),
      r ^ (-theta) * Real.exp (-nu * r)) =
        nu ^ (theta - 1) * Real.Gamma (1 - theta) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (q := -theta) (b := nu)
    (by norm_num) (by linarith) hnu
  norm_num [Real.rpow_one] at h
  simpa only [neg_mul, show -1 + theta = theta - 1 by ring,
    show -theta + 1 = 1 - theta by ring,
    show -(1 - theta) = theta - 1 by ring] using h
/-- L1, positive-gap branch: the kernel mass is uniformly bounded on every
finite window by its explicit infinite-time Gamma mass. -/
theorem restartedSmoothingKernel_integral_le_positive
    {C theta nu T : ℝ}
    (hC : 0 ≤ C) (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hnu : 0 < nu) (hT : 0 ≤ T) :
    (∫ r in (0 : ℝ)..T, restartedSmoothingKernel C theta nu r) ≤
      restartedKernelMassPositive C theta nu := by
  let f0 : ℝ → ℝ := fun r => Real.exp (-nu * r)
  let ftheta : ℝ → ℝ := fun r => r ^ (-theta) * Real.exp (-nu * r)
  have hf0 : IntegrableOn f0 (Set.Ioi 0) := by
    simpa [f0, neg_mul] using integrableOn_exp_mul_Ioi (a := -nu) (by linarith) 0
  have hftheta : IntegrableOn ftheta (Set.Ioi 0) := by
    simpa [ftheta] using
      rpow_neg_mul_exp_integrableOn_Ioi htheta0 htheta1 hnu
  have hsum : IntegrableOn (fun r => f0 r + ftheta r) (Set.Ioi 0) :=
    hf0.add hftheta
  have hnonneg : ∀ᵐ r ∂volume.restrict (Set.Ioi 0),
      0 ≤ f0 r + ftheta r := by
    refine (ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun r hr => ?_)
    exact add_nonneg (Real.exp_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_nonneg _))
  have hsubset : Set.Ioc (0 : ℝ) T ⊆ Set.Ioi 0 := fun _ hr => hr.1
  have hmono :
      (∫ r in (0 : ℝ)..T, f0 r + ftheta r) ≤
        ∫ r in Set.Ioi (0 : ℝ), f0 r + ftheta r := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hsum hnonneg
      (Filter.Eventually.of_forall hsubset)
  have hf0eq : (∫ r in Set.Ioi (0 : ℝ), f0 r) = 1 / nu := by
    calc
      (∫ r in Set.Ioi (0 : ℝ), f0 r) =
          -Real.exp ((-nu) * 0) / (-nu) := by
        simpa [f0] using integral_exp_mul_Ioi (a := -nu) (by linarith) 0
      _ = 1 / nu := by
        rw [mul_zero, Real.exp_zero]
        field_simp
  have hfthetaeq : (∫ r in Set.Ioi (0 : ℝ), ftheta r) =
      nu ^ (theta - 1) * Real.Gamma (1 - theta) := by
    simpa [ftheta] using
      integral_rpow_neg_mul_exp_Ioi htheta0 htheta1 hnu
  have hinside : ∀ r,
      restartedSmoothingKernel C theta nu r = C * (f0 r + ftheta r) := by
    intro r
    dsimp [restartedSmoothingKernel, f0, ftheta]
    ring
  simp_rw [hinside]
  rw [intervalIntegral.integral_const_mul]
  calc
    C * (∫ r in (0 : ℝ)..T, f0 r + ftheta r) ≤
        C * (∫ r in Set.Ioi (0 : ℝ), f0 r + ftheta r) :=
      mul_le_mul_of_nonneg_left hmono hC
    _ = C * ((∫ r in Set.Ioi (0 : ℝ), f0 r) +
        ∫ r in Set.Ioi (0 : ℝ), ftheta r) := by
      rw [MeasureTheory.integral_add hf0 hftheta]
    _ = restartedKernelMassPositive C theta nu := by
      rw [hf0eq, hfthetaeq]
      rfl
/-- The positive-gap smoothing kernel is interval-integrable on every finite
window. -/
theorem restartedSmoothingKernel_intervalIntegrable_positive
    {C theta nu T : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (hnu : 0 < nu) (hT : 0 ≤ T) :
    IntervalIntegrable (restartedSmoothingKernel C theta nu) volume 0 T := by
  let f0 : ℝ → ℝ := fun r => Real.exp (-nu * r)
  let ftheta : ℝ → ℝ := fun r => r ^ (-theta) * Real.exp (-nu * r)
  have hf0 : IntegrableOn f0 (Set.Ioi 0) := by
    simpa [f0, neg_mul] using integrableOn_exp_mul_Ioi (a := -nu) (by linarith) 0
  have hftheta : IntegrableOn ftheta (Set.Ioi 0) := by
    simpa [ftheta] using
      rpow_neg_mul_exp_integrableOn_Ioi htheta0 htheta1 hnu
  have hkernelIoi : IntegrableOn (restartedSmoothingKernel C theta nu)
      (Set.Ioi 0) := by
    have hsum := (hf0.add hftheta).const_mul C
    refine IntegrableOn.congr_fun
      (f := fun r => C * (f0 r + ftheta r))
      (g := restartedSmoothingKernel C theta nu)
      (s := Set.Ioi 0) hsum ?_ measurableSet_Ioi
    intro r _hr
    dsimp [restartedSmoothingKernel, f0, ftheta]
    ring
  have hkernelIci : IntegrableOn (restartedSmoothingKernel C theta nu)
      (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hkernelIoi
  have huIcc : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le hT]
    exact fun _r hr => hr.1
  exact (hkernelIci.mono_set huIcc).intervalIntegrable
/-- A continuous first-exit bootstrap on a compact time interval.

The hypothesis `himprove` is the usual restarted-mild estimate: assuming the
trajectory stays in the radius-`q` tube up to a time `r`, the estimate improves
the whole prefix to radius `q / 2`.  Continuity then rules out a first exit.

The proof uses the continuous running maximum
`r ↦ max_{x ∈ [0,1]} size (r*x)`.  This avoids choosing a least exit time and
is reusable for weak-norm basin-entry arguments. -/
theorem continuousPrefixBootstrap
    {size : ℝ → ℝ} {T q : ℝ}
    (hsize : Continuous size) (hT : 0 ≤ T) (hq : 0 < q)
    (hzero : size 0 ≤ q / 2)
    (himprove : ∀ r, 0 ≤ r → r ≤ T →
      (∀ s, 0 ≤ s → s ≤ r → size s ≤ q) →
        ∀ s, 0 ≤ s → s ≤ r → size s ≤ q / 2) :
    ∀ t, 0 ≤ t → t ≤ T → size t ≤ q / 2 := by
  let runningMax : ℝ → ℝ := fun r =>
    sSup ((fun x : ℝ => size (r * x)) '' Set.Icc (0 : ℝ) 1)
  have hrunning : Continuous runningMax := by
    dsimp [runningMax]
    apply isCompact_Icc.continuous_sSup
    fun_prop
  have hrunning_zero : runningMax 0 = size 0 := by
    simp [runningMax]
  have hle_running : ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → s ≤ r →
      size s ≤ runningMax r := by
    intro r s hr hs hsr
    by_cases hr0 : r = 0
    · subst r
      have hs0 : s = 0 := by linarith
      subst s
      rw [hrunning_zero]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hx : s / r ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg hs hr
        · exact (div_le_one hrpos).2 hsr
      have hcont : Continuous fun x : ℝ => size (r * x) := by fun_prop
      have hbdd : BddAbove
          ((fun x : ℝ => size (r * x)) '' Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.bddAbove_image hcont.continuousOn
      have hmem : size s ∈
          (fun x : ℝ => size (r * x)) '' Set.Icc (0 : ℝ) 1 := by
        refine ⟨s / r, hx, ?_⟩
        field_simp
      exact le_csSup hbdd hmem
  have hglobal : ∀ t, 0 ≤ t → t ≤ T → size t ≤ q := by
    intro t ht htT
    by_contra hnot
    have hqt : q < size t := lt_of_not_ge hnot
    have hrun_t : q < runningMax t :=
      hqt.trans_le (hle_running ht ht (le_refl t))
    have hrun_zero : runningMax 0 < q := by
      rw [hrunning_zero]
      linarith
    have hqmem : q ∈ Set.Icc (runningMax 0) (runningMax t) :=
      ⟨hrun_zero.le, hrun_t.le⟩
    obtain ⟨r, hrIcc, hrexit⟩ :=
      (intermediate_value_Icc ht hrunning.continuousOn) hqmem
    have hrpos : 0 < r := by
      have hrne : r ≠ 0 := by
        intro hre
        subst r
        rw [hrunning_zero] at hrexit
        linarith
      exact lt_of_le_of_ne hrIcc.1 (Ne.symm hrne)
    have hprefix : ∀ s, 0 ≤ s → s ≤ r → size s ≤ q := by
      intro s hs hsr
      exact (hle_running hrIcc.1 hs hsr).trans_eq hrexit
    have himproved := himprove r hrIcc.1 (hrIcc.2.trans htT) hprefix
    have hmax_le : runningMax r ≤ q / 2 := by
      dsimp [runningMax]
      apply csSup_le
      · exact ⟨size 0, ⟨0, by norm_num, by simp⟩⟩
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact himproved (r * x)
          (mul_nonneg hrIcc.1 hx.1)
          (by nlinarith [hx.2, hrIcc.1])
    rw [hrexit] at hmax_le
    linarith
  exact himprove T hT (le_refl T) (fun s hs hsT => hglobal s hs hsT)
end
end Chemotaxis.PDE
end


