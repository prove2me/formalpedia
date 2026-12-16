-- Prove2me | Definitions.hex_47.hex_1b.Def_Chemotaxis_Paper2_IntervalPicardLimitCoeffConv
-- name    : Chemotaxis_Paper2_IntervalPicardLimitCoeffConv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:51:13.725626+00:00
-- url     : https://prove2.me/theorems/471ba8be-6f7b-5cc6-97c6-8a02bbd87896
-- title:
--   Cosine coefficient convergence for the Picard logistic source
-- statement:
--   For $g,h$ continuous on $[0,1]$, the cosine coefficient of $g-h$ is $\widehat g_k-\widehat h_k$ in every mode. If $B\ge 0$ and $|g(x)-h(x)|\le B$ for every $x\in[0,1]$, then
--   $$
--   |\widehat g_k-\widehat h_k|\le 2B\qquad(k\in\mathbb N).
--   $$
--   On $[0,1]$ the lifted logistic source is the pointwise reaction $f(w)=w(a-bw^\alpha)$. For each $M>0$ there is a positive Lipschitz constant for comparing the reactions of any two profiles with values in $[0,M]$. A separate collection of hypotheses records the time horizon, common nonnegative profile bound, and geometric approximation data for the iterates and their limit. Under these hypotheses and spatial continuity of the logistic profiles, the iterate source coefficient converges to the limit source coefficient at each fixed positive time up to the horizon and in each mode.
--
--   The estimates transfer geometric convergence of the spatial profiles in the supremum norm to convergence of their logistic source coefficients.
-- source:
--   Chemotaxis/Paper2/IntervalPicardLimitCoeffConv.lean, lines 65-246, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_3d.hex_11.Def_Chemotaxis_PDE_Interval_IntervalLogisticLipschitz
import Definitions.hex_c7.hex_37.Def_Chemotaxis_Paper2_IntervalMildPicard
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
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
open Chemotaxis.Paper2
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter picardLimit HasContinuousSlices picardIter_geometric picardLimit_bounded
  picardLimit_nonneg picardIter_pointwise_tail_bound)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral cosineCoeffs_abs_le_of_continuous_bounded)
noncomputable section
namespace Chemotaxis.IntervalPicardLimitCoeffConv
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Subtractivity of the cosine functional.**  For `g, h` continuous on `[0,1]`,
`cosineCoeffs (fun x => g x − h x) k = cosineCoeffs g k − cosineCoeffs h k`.
Proved at the real-integral level via `cosineCoeffs_eq_factor_mul_integral`. -/
theorem cosineCoeffs_sub_eq {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (k : ℕ) :
    cosineCoeffs (fun x => g x - h x) k = cosineCoeffs g k - cosineCoeffs h k := by
  have hgi : IntervalIntegrable
      (fun x => Real.cos ((k : ℝ) * Real.pi * x) * g x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (Real.continuous_cos.comp
      (by continuity)).continuousOn.mul hg
  have hhi : IntervalIntegrable
      (fun x => Real.cos ((k : ℝ) * Real.pi * x) * h x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (Real.continuous_cos.comp
      (by continuity)).continuousOn.mul hh
  rw [cosineCoeffs_eq_factor_mul_integral, cosineCoeffs_eq_factor_mul_integral,
    cosineCoeffs_eq_factor_mul_integral]
  have hpoint : ∀ x, Real.cos ((k : ℝ) * Real.pi * x) * (g x - h x)
      = Real.cos ((k : ℝ) * Real.pi * x) * g x
        - Real.cos ((k : ℝ) * Real.pi * x) * h x := fun x => by ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub hgi hhi]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **The cosine functional is `2`-Lipschitz in the sup norm.**  If `g, h` are
continuous on `[0,1]` and `|g x − h x| ≤ B` there, then
`|cosineCoeffs g k − cosineCoeffs h k| ≤ 2·B`. -/
theorem cosineCoeffs_dist_le_of_sup {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    {B : ℝ} (hB : 0 ≤ B)
    (hsup : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x - h x| ≤ B) (k : ℕ) :
    |cosineCoeffs g k - cosineCoeffs h k| ≤ 2 * B := by
  rw [← cosineCoeffs_sub_eq hg hh k]
  exact cosineCoeffs_abs_le_of_continuous_bounded (hg.sub hh) hB hsup k
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On `[0,1]`, `logisticLifted p w x = w⟨x⟩ · (p.a − p.b · (w⟨x⟩)^α)`. -/
theorem logisticLifted_apply_of_mem (p : CM2Params)
    (w : intervalDomainPoint → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    logisticLifted p w x
      = w ⟨x, hx⟩ * (p.a - p.b * (w ⟨x, hx⟩) ^ p.α) := by
  simp only [logisticLifted, intervalDomainLift, hx, dif_pos]
  rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **Slice Lipschitz transfer for the lifted logistic source.**  For two
trajectories whose slices are nonneg and bounded by `M` on `[0,1]`, the lifted
logistic sources differ by at most `Lc·|w⟨x⟩ − w'⟨x⟩|` pointwise on `[0,1]`,
where `Lc` is the reaction Lipschitz constant on `[0,M]`. -/
theorem logisticLifted_slice_dist_le (p : CM2Params)
    {M : ℝ} (hM : 0 < M) :
    ∃ Lc > 0, ∀ (w w' : intervalDomainPoint → ℝ)
      (_hwb : ∀ y, |w y| ≤ M) (_hwnn : ∀ y, 0 ≤ w y)
      (_hw'b : ∀ y, |w' y| ≤ M) (_hw'nn : ∀ y, 0 ≤ w' y)
      {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1),
        |logisticLifted p w x - logisticLifted p w' x|
          ≤ Lc * |w ⟨x, hx⟩ - w' ⟨x, hx⟩| := by
  obtain ⟨Lc, hLc_pos, hLip⟩ :=
    Chemotaxis.IntervalLogisticLipschitz.intervalLogisticReaction_lipschitz_on_nonneg_bounded
      p hM
  refine ⟨Lc, hLc_pos, ?_⟩
  intro w w' hwb hwnn hw'b hw'nn x hx
  rw [logisticLifted_apply_of_mem p w hx, logisticLifted_apply_of_mem p w' hx]
  exact hLip (w ⟨x, hx⟩) (w' ⟨x, hx⟩)
    (hwnn _) (le_trans (le_abs_self _) (hwb _))
    (hw'nn _) (le_trans (le_abs_self _) (hw'b _))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Standalone (cone-satisfiable) bundle of the ball / geometric facts the
coefficient-convergence proof consumes.  Carries its own scalars; no
`MildExistenceData` index, so it is constructible from the cone's internal iterate
ball/geometric data without the (false-in-cone) `hmapsTo_nn`/`hmapsTo_pos`. -/
structure PicardConvFacts (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) where
  T : ℝ
  M : ℝ
  K : ℝ
  C₀ : ℝ
  hM : 0 < M
  hK : K < 1
  hK_nn : 0 ≤ K
  hC₀ : 0 ≤ C₀
  hball : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    |picardIter p u₀ n t x| ≤ M
  hball_nn : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    0 ≤ picardIter p u₀ n t x
  hgeom : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    |picardIter p u₀ (n + 1) t x - picardIter p u₀ n t x| ≤ K ^ n * C₀
  hlim_ball : ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    |picardLimit p u₀ T t x| ≤ M
  hlim_nn : ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    0 ≤ picardLimit p u₀ T t x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- **`hconv` for the Picard limit, from the cone-satisfiable facts package.**

Identical content to `picardIter_logisticCoeff_tendsto_limit`, but consuming the
standalone `PicardConvFacts` (which the cone construction CAN produce) instead of a
`MildExistenceData` (which it cannot — see `PicardConvFacts`' docstring).  The
`MildExistenceData` version reduces to this one via
`picardConvFacts_of_mildExistenceData`. -/
theorem picardIter_logisticCoeff_tendsto_limit_of_facts
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (F : PicardConvFacts p u₀)
    (hLcont_iter : ∀ (n : ℕ) (σ : ℝ), 0 < σ → σ ≤ F.T →
      ContinuousOn (logisticLifted p (picardIter p u₀ n σ)) (Set.Icc (0 : ℝ) 1))
    (hLcont_lim : ∀ (σ : ℝ), 0 < σ → σ ≤ F.T →
      ContinuousOn (logisticLifted p (picardLimit p u₀ F.T σ)) (Set.Icc (0 : ℝ) 1))
    {σ : ℝ} (hσ : 0 < σ) (hσT : σ ≤ F.T) (k : ℕ) :
    Tendsto
      (fun n => cosineCoeffs (logisticLifted p (picardIter p u₀ n σ)) k)
      atTop (nhds (cosineCoeffs (logisticLifted p (picardLimit p u₀ F.T σ)) k)) := by
  obtain ⟨Lc, hLc_pos, hLip⟩ := logisticLifted_slice_dist_le p F.hM
  have h1K : (0 : ℝ) < 1 - F.K := by linarith [F.hK]
  set c : ℕ → ℝ := fun n => 2 * (Lc * (F.K ^ n * F.C₀ / (1 - F.K))) with hc
  have hc_tendsto : Tendsto c atTop (nhds 0) := by
    have hpow : Tendsto (fun n => F.K ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one F.hK_nn F.hK
    have : Tendsto (fun n => 2 * (Lc * (F.K ^ n * F.C₀ / (1 - F.K))))
        atTop (nhds (2 * (Lc * (0 * F.C₀ / (1 - F.K))))) := by
      apply Tendsto.const_mul
      apply Tendsto.const_mul
      apply Tendsto.div_const
      exact (hpow.mul_const F.C₀)
    simpa [hc] using (by simpa using this)
  have hdist : ∀ n,
      |cosineCoeffs (logisticLifted p (picardIter p u₀ n σ)) k
        - cosineCoeffs (logisticLifted p (picardLimit p u₀ F.T σ)) k| ≤ c n := by
    intro n
    have hB_nn : (0 : ℝ) ≤ Lc * (F.K ^ n * F.C₀ / (1 - F.K)) :=
      mul_nonneg hLc_pos.le
        (div_nonneg (mul_nonneg (pow_nonneg F.hK_nn n) F.hC₀) h1K.le)
    have hsup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |logisticLifted p (picardIter p u₀ n σ) x
          - logisticLifted p (picardLimit p u₀ F.T σ) x|
          ≤ Lc * (F.K ^ n * F.C₀ / (1 - F.K)) := by
      intro x hx
      have htail : |picardIter p u₀ n σ ⟨x, hx⟩
          - picardLimit p u₀ F.T σ ⟨x, hx⟩| ≤ F.K ^ n * F.C₀ / (1 - F.K) :=
        picardIter_pointwise_tail_bound p u₀ F.hK F.hK_nn F.hC₀ F.hgeom σ hσ hσT
          ⟨x, hx⟩ n
      calc |logisticLifted p (picardIter p u₀ n σ) x
              - logisticLifted p (picardLimit p u₀ F.T σ) x|
          ≤ Lc * |picardIter p u₀ n σ ⟨x, hx⟩
                  - picardLimit p u₀ F.T σ ⟨x, hx⟩| :=
            hLip (picardIter p u₀ n σ) (picardLimit p u₀ F.T σ)
              (fun y => F.hball n σ hσ hσT y) (fun y => F.hball_nn n σ hσ hσT y)
              (fun y => F.hlim_ball σ hσ hσT y) (fun y => F.hlim_nn σ hσ hσT y) hx
        _ ≤ Lc * (F.K ^ n * F.C₀ / (1 - F.K)) :=
            mul_le_mul_of_nonneg_left htail hLc_pos.le
    have := cosineCoeffs_dist_le_of_sup (hLcont_iter n σ hσ hσT)
      (hLcont_lim σ hσ hσT) hB_nn hsup k
    simpa [hc] using this
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg) _ hc_tendsto
  intro n
  rw [Real.dist_eq]
  exact hdist n
end Chemotaxis.IntervalPicardLimitCoeffConv
end
end


