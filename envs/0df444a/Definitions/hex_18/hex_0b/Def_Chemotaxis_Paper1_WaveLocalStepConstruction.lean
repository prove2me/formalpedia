-- Prove2me | Definitions.hex_18.hex_0b.Def_Chemotaxis_Paper1_WaveLocalStepConstruction
-- name    : Chemotaxis_Paper1_WaveLocalStepConstruction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:35.08005+00:00
-- url     : https://prove2.me/theorems/180b25df-811e-5ae7-92ae-918f00ac5c41
-- title:
--   Local implicit Green steps with weighted source control
-- statement:
--   For chemotaxis parameters $p$, a frozen profile $u$, and a previous iterate $Z$, all profiles being defined on $\mathbb R$, the definitions specify a fixed source $R$, its Green profile $W$, and a derivative coefficient independent of the particular step. With $U$ denoting the exponential upper barrier of rate $\kappa$ and height $M$, the step data require
--   $$
--   0\le W(x)\le U(x),\qquad |R(x)|\le B U(x)\quad\text{for every }x\in\mathbb R.
--   $$
--   For $\lambda>0$, the auxiliary facts give $W\in C^2(\mathbb R)$, the exact implicit step equation with right-hand side $Z$ and time step $1/\lambda$, and $|W'(x)|\le\Lambda$ for every $x\in\mathbb R$. Writing $r_+$ and $r_-$ for the positive and negative Green roots, respectively, the weighted derivative coefficient is
--   $$
--   A=\frac{1}{r_+-r_-}\left(\frac{r_+B}{r_+-\kappa}+\frac{(-r_-)B}{-r_- -\kappa}\right).
--   $$
--   It is nonnegative when $\lambda>0$, $\kappa<r_+$, $\kappa<-r_-$, and $B\ge0$. Under these restrictions and $\kappa,M\ge0$, one has $|W'(x)|\le A U(x)$ for every $x\in\mathbb R$. The two existence statements have common visible restrictions $\lambda>0$, $0<\kappa<\min\{r_+,-r_-\}$, $M>0$, and $B\ge0$. One is formulated for previous-iterate data and the other for a frozen profile in the monotone wave trap and a full previous iterate. The excerpts do not display the complete existence hypotheses.
--
--   The step data collect solvability, range control, and derivative estimates for a single update. Separate order data require $W(x)\le Z(x)$ for every $x$ and $W(y)\le W(x)$ whenever $x\le y$. Neither order property is part of the fixed-source data.
-- source:
--   Chemotaxis/Paper1/WaveLocalStepConstruction.lean, lines 19-242, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_28.hex_4f.Def_Chemotaxis_Paper1_WaveLocalSourceSchauder
import Definitions.hex_ec.hex_c8.Def_Chemotaxis_Paper1_WaveLocalSourceTrap
import Definitions.hex_cb.hex_26.Def_Chemotaxis_Paper1_WavePaperWaveDerivative
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A genuine fixed source together with the a-priori range of its Green
profile. -/
structure PaperLocalFixedStepData
    (p : CMParams) (c lam M κ Λ B : ℝ) (u Z : ℝ → ℝ) where
  fixed : PaperStepFixedSourceCore p c lam M κ Λ u Z
  range : ∀ x, fixed.W x ∈ Set.Icc (0 : ℝ) (upperBarrier κ M x)
  sourceWeightedBound :
    ∀ x, |fixed.R x| ≤ B * upperBarrier κ M x
/-- The local source Schauder construction produces the exact genuine paper
source equation after the tail-free maximum principles deactivate the spatial
clamp. -/
theorem paperLocalFixedStepData_exists_of_oldData
    (p : CMParams)
    {c lam M κ Λ B H : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 < κ) (hM : 0 < M) (hB : 0 ≤ B)
    (hu : InMonotoneWaveTrapSet κ M u)
    (hZ : PaperFixedSourceOldData κ M Z)
    (hsourceScalar :
      |(-p.χ * p.m)| * M ^ (p.m - 1) * M ^ p.γ *
            greenWeightedMass1 c lam κ * B
        + (1 + |p.χ| * M ^ (p.m - 1) * M ^ p.γ
            + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1))
        + lam ≤ B)
    (hHolder :
      Classical.choose
        (paperFixedSourceMap_holder_kernel_of_oldData
          (p := p) (c := c) (lam := lam) (M := M) (κ := κ) (B := B)
          (u := u) (Z := Z)
          hlam hrpκ hrmκ hκ.le hM hB hu.trap hZ) ≤ H)
    (hbarrier : PaperUpperBarrierSuperScalarConditions p c κ M)
    (hΛ : Λ = 2 * (greenDelta c lam)⁻¹ * (B * M)) :
    ∃ d : PaperLocalFixedStepData p c lam M κ Λ B u Z,
      PaperLocalHolderSourceBox κ M (paperWeightedHolderExponent p) B H
        d.fixed.R := by
  obtain ⟨R, hR, hRfix⟩ :=
    paperFixedSourceMap_exists_fixed_local_of_oldData
      p (c := c) (lam := lam) (M := M) (κ := κ) (B := B) (H := H)
      (u := u) (Z := Z)
      hlam hrpκ hrmκ hκ.le hM hB hu hZ hsourceScalar hHolder
  have hIcc : ∀ x, greenConv c lam R x ∈
      Set.Icc (0 : ℝ) (upperBarrier κ M x) :=
    paperFixedSource_truncation_inactive_local_of_oldData
      (p := p) (c := c) (lam := lam) (M := M) (κ := κ)
      (u := u) (Z := Z) (R := R)
      hlam hκ hM hB hu hZ hbarrier hR hRfix
  have htrunc :
      paperFixedSourceMap p c lam M κ u Z R =
        paperStepSource p c lam u Z (fun x => greenConv c lam R x) :=
    paperStepSource_truncated_eq_paperStepSource_of_Icc
      (p := p) (c := c) (lam := lam) (M := M) (κ := κ)
      (u := u) (Z := Z) (R := R) hM.le hIcc
  have hsource :
      R = paperStepSource p c lam u Z (fun x => greenConv c lam R x) := by
    calc
      R = paperFixedSourceMap p c lam M κ u Z R := hRfix.symm
      _ = paperStepSource p c lam u Z (fun x => greenConv c lam R x) := htrunc
  have hRbound : ∀ y, |R y| ≤ B * M := by
    intro y
    calc
      |R y| ≤ B * upperBarrier κ M y := hR.bound y
      _ ≤ B * M :=
        mul_le_mul_of_nonneg_left (upperBarrier_le_M κ M y) hB
  let fixed : PaperStepFixedSourceCore p c lam M κ Λ u Z :=
    { R := R
      source_eq := hsource
      R_cont := hR.cont
      R_bound_const := B * M
      R_bound := hRbound
      R_bound_eq := hΛ }
  let d : PaperLocalFixedStepData p c lam M κ Λ B u Z :=
    { fixed := fixed
      range := by
        intro x
        simpa [fixed, PaperStepFixedSourceCore.W] using hIcc x
      sourceWeightedBound := by
        intro x
        simpa [fixed] using hR.bound x }
  exact ⟨d, by simpa [d, fixed] using hR⟩
/-- Backwards-compatible local-step constructor for a full Rothe old
iterate. -/
theorem paperLocalFixedStepData_exists_of_trap
    (p : CMParams)
    {c lam M κ Λ B H : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 < κ) (hM : 0 < M) (hB : 0 ≤ B)
    (hu : InMonotoneWaveTrapSet κ M u)
    (hZ : PaperIterateBase p c κ M u Z)
    (hsourceScalar :
      |(-p.χ * p.m)| * M ^ (p.m - 1) * M ^ p.γ *
            greenWeightedMass1 c lam κ * B
        + (1 + |p.χ| * M ^ (p.m - 1) * M ^ p.γ
            + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1))
        + lam ≤ B)
    (hHolder :
      Classical.choose
        (paperFixedSourceMap_holder_kernel
          (p := p) (c := c) (lam := lam) (M := M) (κ := κ) (B := B)
          (u := u) (Z := Z)
          hlam hrpκ hrmκ hκ.le hM hB hu.trap hZ) ≤ H)
    (hbarrier : PaperUpperBarrierSuperScalarConditions p c κ M)
    (hΛ : Λ = 2 * (greenDelta c lam)⁻¹ * (B * M)) :
    ∃ d : PaperLocalFixedStepData p c lam M κ Λ B u Z,
      PaperLocalHolderSourceBox κ M (paperWeightedHolderExponent p) B H
        d.fixed.R := by
  let hZold := hZ.toFixedSourceOldData hκ.le hM.le
  apply paperLocalFixedStepData_exists_of_oldData
    p hlam hrpκ hrmκ hκ hM hB hu hZold hsourceScalar
  · simpa using hHolder
  · exact hbarrier
  · exact hΛ
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace PaperLocalFixedStepData
/-- Uniform coefficient in the weighted Green derivative estimate.  It is
record-independent because the source Schauder construction now retains its
global weight `B` in the type of every local step. -/
def paperStepWeightedDerivCoeff (c lam κ B : ℝ) : ℝ :=
  (greenDelta c lam)⁻¹ *
    (greenRootPlus c lam *
        (B / (greenRootPlus c lam - κ)) +
      (-greenRootMinus c lam) *
        (B / (-(greenRootMinus c lam + κ))))
theorem step_op
    {p : CMParams} {c lam M κ Λ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam) (d : PaperLocalFixedStepData p c lam M κ Λ B u Z) :
    ∀ x, paperImplicitStepOp p c (1 / lam) u d.fixed.W x = Z x :=
  smooth_paperStep_step_op_of_core hlam d.fixed.analyticCore
theorem contDiff_two
    {p : CMParams} {c lam M κ Λ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam) (d : PaperLocalFixedStepData p c lam M κ Λ B u Z) :
    ContDiff ℝ 2 d.fixed.W :=
  paperStep_contDiff_two_of_core hlam d.fixed.analyticCore
theorem deriv_le
    {p : CMParams} {c lam M κ Λ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam) (d : PaperLocalFixedStepData p c lam M κ Λ B u Z) :
    ∀ x, |deriv d.fixed.W x| ≤ Λ :=
  (smooth_paperStep_basic_regular_of_core hlam d.fixed.analyticCore).2.2
/-- Coefficient in the weighted Green derivative estimate. -/
def weightedDerivCoeff
    {p : CMParams} {M Λ B : ℝ} {u Z : ℝ → ℝ}
    (c lam κ : ℝ) (_d : PaperLocalFixedStepData p c lam M κ Λ B u Z) : ℝ :=
  paperStepWeightedDerivCoeff c lam κ B
theorem weightedDerivCoeff_nonneg
    {p : CMParams} {c lam M κ Λ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hB : 0 ≤ B)
    (d : PaperLocalFixedStepData p c lam M κ Λ B u Z) :
    0 ≤ d.weightedDerivCoeff c lam κ := by
  unfold weightedDerivCoeff
  have hδ : 0 < greenDelta c lam := greenDelta_pos hlam
  have hrp : 0 < greenRootPlus c lam := greenRootPlus_pos hlam
  have hrm : greenRootMinus c lam < 0 := greenRootMinus_neg hlam
  have hdenp : 0 < greenRootPlus c lam - κ := by linarith
  have hdenm : 0 < -(greenRootMinus c lam + κ) := by linarith
  exact mul_nonneg (inv_nonneg.mpr hδ.le)
    (add_nonneg
      (mul_nonneg hrp.le (div_nonneg hB hdenp.le))
      (mul_nonneg (neg_nonneg.mpr hrm.le)
        (div_nonneg hB hdenm.le)))
/-- The fixed source's weighted box yields a derivative bound with the same
exponential upper barrier, rather than only a global constant. -/
theorem deriv_abs_le_weighted_barrier
    {p : CMParams} {c lam M κ Λ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (d : PaperLocalFixedStepData p c lam M κ Λ B u Z) :
    ∀ x, |deriv d.fixed.W x| ≤
      d.weightedDerivCoeff c lam κ * upperBarrier κ M x := by
  intro x
  have hHi : ∀ t, IntegrableOn
      (gWeight (greenRootPlus c lam) d.fixed.R) (Set.Ioi t) :=
    fun t => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) d.fixed.R_cont
      d.fixed.R_bound t
  have hLo : ∀ t, IntegrableOn
      (gWeight (greenRootMinus c lam) d.fixed.R) (Set.Iic t) :=
    fun t => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) d.fixed.R_cont
      d.fixed.R_bound t
  have hraw := deriv_greenConv_abs_le_upperBarrier_of_source_bound
    (c := c) (lam := lam) hlam hrpκ hrmκ hκ hM
      hB d.fixed.R_cont d.sourceWeightedBound hHi hLo x
  change |deriv (greenConv c lam d.fixed.R) x| ≤ _ at hraw
  change |deriv (greenConv c lam d.fixed.R) x| ≤ _
  calc
    |deriv (greenConv c lam d.fixed.R) x| ≤
        (greenDelta c lam)⁻¹ *
          (greenRootPlus c lam *
              (B * upperBarrier κ M x /
                (greenRootPlus c lam - κ)) +
            (-greenRootMinus c lam) *
              (B * upperBarrier κ M x /
                (-(greenRootMinus c lam + κ)))) := hraw
    _ = d.weightedDerivCoeff c lam κ * upperBarrier κ M x := by
      unfold weightedDerivCoeff paperStepWeightedDerivCoeff
      ring
end PaperLocalFixedStepData
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The two genuine order facts not supplied by the local source Schauder
construction itself.  They are the output of the parabolic comparison and
Route-A derivative maximum principles. -/
structure PaperLocalFixedStepRestData
    (p : CMParams) (c lam M κ Λ B : ℝ) (u Z : ℝ → ℝ)
    (d : PaperLocalFixedStepData p c lam M κ Λ B u Z) where
  le_old : ∀ x, d.fixed.W x ≤ Z x
  anti : Antitone d.fixed.W
end Chemotaxis.Paper1
end
end


