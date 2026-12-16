-- Prove2me | Definitions.hex_b7.hex_22.Def_Chemotaxis_Paper1_WaveRotheSuperBarrier
-- name    : Chemotaxis_Paper1_WaveRotheSuperBarrier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:08.711149+00:00
-- url     : https://prove2.me/theorems/b72255f8-d9a4-5ce1-94de-23a99c37b551
-- title:
--   Upper Barrier Regularity at Comparison Maxima
-- statement:
--   For $\kappa,M\in\mathbb R$, let $B(x)=\min\{M,e^{-\kappa x}\}$ on $\mathbb R$. The barrier is $C^2$ at every $x$ such that $e^{-\kappa x}\ne M$. If $\kappa>0$, $M>0$, and $W\colon\mathbb R\to\mathbb R$ is differentiable at a local maximum $x$ of $W-B$, then
--   $$
--   e^{-\kappa x}\ne M.
--   $$
--   The local maximum need not have positive value.
--
--   These auxiliary facts ensure that any such comparison maximum lies on a smooth branch of the upper barrier.
-- source:
--   Chemotaxis/Paper1/WaveRotheSuperBarrier.lean, lines 29-137, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- **`Ū` is `C²` at every non-interface point.**  If `exp(-κ x) ≠ M`, then
`upperBarrier κ M` is `ContDiffAt ℝ 2` at `x`. -/
theorem upperBarrier_contDiffAt_two_of_ne_interface {κ M x : ℝ}
    (hx : Real.exp (-κ * x) ≠ M) :
    ContDiffAt ℝ 2 (upperBarrier κ M) x := by
  rcases lt_trichotomy (Real.exp (-κ * x)) M with hlt | heq | hgt
  · -- exponential region: locally `Ū = expDecay κ`, which is C²
    have hEq : upperBarrier κ M =ᶠ[𝓝 x] expDecay κ :=
      upperBarrier_eventuallyEq_exp_of_lt hlt
    have hC2 : ContDiffAt ℝ 2 (expDecay κ) x := by
      have : ContDiff ℝ 2 (expDecay κ) := by
        unfold expDecay
        exact (Real.contDiff_exp).comp
          ((contDiff_const.mul contDiff_id).neg)
      exact this.contDiffAt
    exact hC2.congr_of_eventuallyEq hEq
  · exact absurd heq hx
  · -- constant region: locally `Ū = M`, which is C²
    have hEq : upperBarrier κ M =ᶠ[𝓝 x] (fun _ : ℝ => M) :=
      upperBarrier_eventuallyEq_const_of_lt hgt
    have hC2 : ContDiffAt ℝ 2 (fun _ : ℝ => M) x := contDiffAt_const
    exact hC2.congr_of_eventuallyEq hEq
/-- **The positive-max of `φ = W − Ū` avoids the kink.**  If `W` is differentiable
at `x`, `φ = W − Ū` has a local max at `x`, `0 < κ` and `0 < M`, then
`exp(-κ x) ≠ M`. -/
theorem maxSub_upperBarrier_ne_interface {κ M : ℝ} {W : ℝ → ℝ} {x : ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    (hWdiff : DifferentiableAt ℝ W x)
    (hmax : IsLocalMax (fun y => W y - upperBarrier κ M y) x) :
    Real.exp (-κ * x) ≠ M := by
  intro hint
  set w' := deriv W x with hw'
  have hWhas : HasDerivAt W w' x := hWdiff.hasDerivAt
  -- `Ū` agrees with `expDecay κ` on a right neighbourhood within `Ici x`
  -- (on `Ici x` near `x` we have `y ≥ x`, so `exp(-κy) ≤ M`, hence `Ū = expDecay`).
  have hUx_exp : upperBarrier κ M x = expDecay κ x := by
    rw [upperBarrier_eq_exp_of_exp_le hint.le]; simp [expDecay]
  have hUx_M : upperBarrier κ M x = M := upperBarrier_eq_M_of_le_exp hint.ge
  have hEqR : upperBarrier κ M =ᶠ[𝓝[Set.Ici x] x] expDecay κ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyge : x ≤ y := hy
    have hyexp : Real.exp (-κ * y) ≤ M := by
      rw [← hint]; apply Real.exp_le_exp.mpr; nlinarith [hyge, hκ]
    rw [upperBarrier_eq_exp_of_exp_le hyexp]; simp [expDecay]
  have hEqL : upperBarrier κ M =ᶠ[𝓝[Set.Iic x] x] (fun _ : ℝ => M) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyle : y ≤ x := hy
    have hyexp : M ≤ Real.exp (-κ * y) := by
      rw [← hint]; apply Real.exp_le_exp.mpr; nlinarith [hyle, hκ]
    rw [upperBarrier_eq_M_of_le_exp hyexp]
  -- one-sided derivatives of `Ū`: `-κM` on `Ici x`, `0` on `Iic x`
  have hŪhasR : HasDerivWithinAt (upperBarrier κ M) (-κ * M) (Set.Ici x) x := by
    have hbase : HasDerivWithinAt (expDecay κ) (-κ * expDecay κ x) (Set.Ici x) x :=
      (expDecay_hasDerivAt κ x).hasDerivWithinAt
    have hbase' : HasDerivWithinAt (expDecay κ) (-κ * M) (Set.Ici x) x := by
      have : expDecay κ x = M := by rw [← hUx_exp]; exact hUx_M
      rwa [this] at hbase
    exact hbase'.congr_of_eventuallyEq hEqR hUx_exp
  have hŪhasL : HasDerivWithinAt (upperBarrier κ M) (0 : ℝ) (Set.Iic x) x := by
    have hbase : HasDerivWithinAt (fun _ : ℝ => M) (0 : ℝ) (Set.Iic x) x :=
      (hasDerivWithinAt_const x (Set.Iic x) M)
    exact hbase.congr_of_eventuallyEq hEqL hUx_M
  -- one-sided derivatives of `φ = W − Ū`
  have hWR : HasDerivWithinAt W w' (Set.Ici x) x := hWhas.hasDerivWithinAt
  have hWL : HasDerivWithinAt W w' (Set.Iic x) x := hWhas.hasDerivWithinAt
  have hφR : HasDerivWithinAt (fun y => W y - upperBarrier κ M y)
      (w' - (-κ * M)) (Set.Ici x) x := hWR.sub hŪhasR
  have hφL : HasDerivWithinAt (fun y => W y - upperBarrier κ M y)
      (w' - 0) (Set.Iic x) x := hWL.sub hŪhasL
  -- local max on each side
  have hmaxR : IsLocalMaxOn (fun y => W y - upperBarrier κ M y) (Set.Ici x) x :=
    hmax.on (Set.Ici x)
  have hmaxL : IsLocalMaxOn (fun y => W y - upperBarrier κ M y) (Set.Iic x) x :=
    hmax.on (Set.Iic x)
  -- `1 ∈ posTangentConeAt (Ici x) x`, `-1 ∈ posTangentConeAt (Iic x) x`
  have h1R : (1 : ℝ) ∈ posTangentConeAt (Set.Ici x) x := by
    apply mem_posTangentConeAt_of_segment_subset
    intro z hz
    have hsub : segment ℝ x (x + 1) ⊆ Set.Icc x (x + 1) :=
      segment_subset_Icc (by linarith)
    exact (Set.mem_Icc.mp (hsub hz)).1
  have h1L : (-1 : ℝ) ∈ posTangentConeAt (Set.Iic x) x := by
    apply mem_posTangentConeAt_of_segment_subset
    intro z hz
    -- segment is symmetric: segment x (x + -1) = segment (x-1) x ⊆ Icc (x-1) x
    rw [segment_symm] at hz
    have hsub : segment ℝ (x + -1) x ⊆ Set.Icc (x + -1) x :=
      segment_subset_Icc (by linarith)
    exact (Set.mem_Icc.mp (hsub hz)).2
  -- fderiv sign at the local max
  have hRfderiv := hmaxR.hasFDerivWithinAt_nonpos hφR.hasFDerivWithinAt h1R
  have hLfderiv := hmaxL.hasFDerivWithinAt_nonpos hφL.hasFDerivWithinAt h1L
  -- the fderiv of a `HasDerivWithinAt`-function applied to `t` is
  -- `toSpanSingleton ℝ f' t = t • f'`
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
    neg_mul, sub_zero] at hRfderiv hLfderiv
  -- hRfderiv : (w' - (-κ*M)) ≤ 0 ;  hLfderiv : -w' ≤ 0  i.e.  0 ≤ w'
  have hκM : 0 < κ * M := mul_pos hκ hM
  nlinarith [hRfderiv, hLfderiv, hκM]
end Chemotaxis.Paper1
end
end


