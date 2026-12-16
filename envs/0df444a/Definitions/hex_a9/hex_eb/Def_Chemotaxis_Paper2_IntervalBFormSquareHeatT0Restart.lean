-- Prove2me | Definitions.hex_a9.hex_eb.Def_Chemotaxis_Paper2_IntervalBFormSquareHeatT0Restart
-- name    : Chemotaxis_Paper2_IntervalBFormSquareHeatT0Restart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:11.830602+00:00
-- url     : https://prove2.me/theorems/a9eb2fe8-7e7d-51b6-8501-891503c74a8d
-- title:
--   Restarted squared heat barrier on a Neumann strip
-- statement:
--   A time shift replaces $F(t,x)$ by $F(\tau+s,x)$. For the restarted barrier write $h(s,x)=S_N(\tau+s)f(x)$ and $w(s,x)=e^{-M(\tau+s)}h(s,x)^2$. The residual identity is imposed for every $0<s<L$ and $0<x<1$ and reads
--   $$
--   w_s-w_{xx}-B(\tau+s,x)w_x-C(\tau+s,x)w=e^{-M(\tau+s)}\bigl(-Mh^2-2h_x^2-2B(\tau+s,x)hh_x-C(\tau+s,x)h^2\bigr).
--   $$
--   The derivative data give continuity on $[0,L]\times[0,1]$ and differentiability of the shifted heat profile sufficient for the barrier derivatives and the homogeneous Neumann conditions $w_x(s,0)=w_x(s,1)=0$ for $0<s<L$. The comparison data also require $L>0$, regular shifted coefficients, a classical supersolution for the same shifted operator with homogeneous Neumann boundary conditions, and a separate initial comparison $w(0,x)\le u(\tau,x)$ on $[0,1]$. The auxiliary residual estimate gives a nonpositive residual throughout the open strip if $A^2/2+D\le M$, $|B(\tau+s,x)|\le A$, and $-C(\tau+s,x)\le D$, with both coefficient bounds imposed throughout that strip.
--
--   These objects separate the interior subsolution inequality from the comparison at the restart time. The residual identity does not prescribe a trace at $s=0$.
-- source:
--   Chemotaxis/Paper2/IntervalBFormSquareHeatT0Restart.lean, lines 17-418, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ad.hex_80.Def_Chemotaxis_Paper2_IntervalBFormLinearDriftComparisonRegular
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Shift a two-variable field from the original time `τ` to restart time `s`. -/
def restartTimeShift (τ : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun s x => F (τ + s) x
/-- The squared heat barrier viewed on the restarted strip. -/
def restartedSquareHeatBarrier (τ M : ℝ) (f : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  restartTimeShift τ (squareHeatBarrier M f)
/-- The t>0 residual identity for the squared heat barrier on a restarted
strip.  This deliberately has no `s = 0` trace field: the comparison initial
condition is supplied separately at the positive original time `τ`. -/
structure SquareHeatRestartCalculus
    (L τ M : ℝ) (f : ℝ → ℝ) (B C : ℝ → ℝ → ℝ) : Prop where
  residual_eq :
    ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
      neumannLinearDriftResidual
          (restartTimeShift τ B) (restartTimeShift τ C)
          (restartedSquareHeatBarrier τ M f) s x =
        Real.exp (-M * (τ + s)) *
          squareHeatResidualCore M (B (τ + s) x) (C (τ + s) x)
            (Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f x)
            (deriv (fun z : ℝ =>
              Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                (τ + s) f z) x)
/-- The complete regular comparison package needed on one restarted strip. -/
structure SquareHeatRestartStripData
    (L τ A D M : ℝ) (f : ℝ → ℝ) (B C u : ℝ → ℝ → ℝ) : Prop where
  length_pos : 0 < L
  coeff :
    NeumannLinearDriftCoefficientsRegular L
      (restartTimeShift τ B) (restartTimeShift τ C)
  super :
    IsClassicalNeumannLinearDriftSuperSolution L
      (restartTimeShift τ B) (restartTimeShift τ C)
      (restartTimeShift τ u)
  barrier_reg :
    NeumannLinearDriftSubSolutionRegularity L
      (restartTimeShift τ B) (restartTimeShift τ C)
      (restartedSquareHeatBarrier τ M f)
  calculus : SquareHeatRestartCalculus L τ M f B C
  M_bound : A ^ 2 / 2 + D ≤ M
  drift_bound :
    ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
      |B (τ + s) x| ≤ A
  reaction_neg_bound :
    ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
      -C (τ + s) x ≤ D
  initial :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      squareHeatBarrier M f τ x ≤ u τ x
/-- Local positive-time semigroup facts sufficient to assemble the restarted
squared barrier.  The time trace is the shifted map `s ↦ S(τ+s)f`; no field
mentions the degenerate value of `S(0)`. -/
structure SquareHeatRestartDerivativeData
    (L τ M : ℝ) (f : ℝ → ℝ) : Prop where
  continuousOn_rect :
    ContinuousOn (fun p : ℝ × ℝ => restartedSquareHeatBarrier τ M f p.1 p.2)
      (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) 1)
  time_hasDerivAt :
    ∀ ⦃s x : ℝ⦄,
      0 < s → s < L → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt
          (fun r : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + r) f x)
          (deriv (fun r : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + r) f x) s) s
  space_hasDerivAt :
    ∀ ⦃s x : ℝ⦄,
      0 < s → s < L → x ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt
          (fun y : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f y)
          (deriv (fun y : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f y) x) x
  space_second_hasDerivAt :
    ∀ ⦃s x : ℝ⦄,
      0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        HasDerivAt
          (fun y : ℝ =>
            deriv (fun z : ℝ =>
              Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                (τ + s) f z) y)
          (deriv (fun y : ℝ =>
            deriv (fun z : ℝ =>
              Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                (τ + s) f z) y) x) x
  heat_eq :
    ∀ ⦃s x : ℝ⦄,
      0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        deriv (fun r : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + r) f x) s =
          deriv (fun y : ℝ =>
            deriv (fun z : ℝ =>
              Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                (τ + s) f z) y) x
  neumann :
    ∀ s, 0 < s → s < L →
      deriv (fun x : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
          (τ + s) f x) 0 = 0 ∧
      deriv (fun x : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
          (τ + s) f x) 1 = 0
  bounded : BoundedOnIntervalStrip L (restartedSquareHeatBarrier τ M f)
 theorem restartedSquareHeatBarrier_time_hasDerivAt
    {τ M : ℝ} {f : ℝ → ℝ} {s x : ℝ}
    (hS :
      HasDerivAt
        (fun r : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + r) f x)
        (deriv (fun r : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + r) f x) s) s) :
    HasDerivAt (fun r : ℝ => restartedSquareHeatBarrier τ M f r x)
      (Real.exp (-M * (τ + s)) *
        (-M *
          (Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + s) f x) ^ 2 +
          2 *
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f x *
            deriv (fun r : ℝ =>
              Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                (τ + r) f x) s)) s := by
  have hinner :
      HasDerivAt (fun r : ℝ => -M * (τ + r)) (-M) s := by
    refine (((hasDerivAt_const (x := s) (c := τ)).add
      (hasDerivAt_id s)).const_mul (-M)).congr_deriv ?_
    ring
  have hE :
      HasDerivAt (fun r : ℝ => Real.exp (-M * (τ + r)))
        (Real.exp (-M * (τ + s)) * (-M)) s := by
    exact (Real.hasDerivAt_exp (-M * (τ + s))).comp s hinner
  have hSq := hS.mul hS
  have h := hE.mul hSq
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp [restartedSquareHeatBarrier, restartTimeShift, squareHeatBarrier,
      Pi.mul_apply, pow_two]
  · (try simp [Pi.mul_apply])
    ring_nf
 theorem restartedSquareHeatBarrier_space_hasDerivAt
    {τ M : ℝ} {f : ℝ → ℝ} {s x : ℝ}
    (hS :
      HasDerivAt
        (fun y : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + s) f y)
        (deriv (fun y : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + s) f y) x) x) :
    HasDerivAt (fun y : ℝ => restartedSquareHeatBarrier τ M f s y)
      (Real.exp (-M * (τ + s)) *
        (2 *
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + s) f x *
          deriv (fun y : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f y) x)) x := by
  have hE :
      HasDerivAt (fun _y : ℝ => Real.exp (-M * (τ + s))) 0 x :=
    hasDerivAt_const x _
  have hSq := hS.mul hS
  have h := hE.mul hSq
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp [restartedSquareHeatBarrier, restartTimeShift, squareHeatBarrier,
      Pi.mul_apply, pow_two]
  · (try simp [Pi.mul_apply])
    ring_nf
 theorem restartedSquareHeatBarrier_space_deriv_eq
    {L τ M : ℝ} {f : ℝ → ℝ}
    (H : SquareHeatRestartDerivativeData L τ M f)
    {s y : ℝ} (hs0 : 0 < s) (hsL : s < L)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (fun z : ℝ => restartedSquareHeatBarrier τ M f s z) y =
      Real.exp (-M * (τ + s)) *
        (2 *
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + s) f y *
          deriv (fun z : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f z) y) := by
  exact (restartedSquareHeatBarrier_space_hasDerivAt
    (H.space_hasDerivAt hs0 hsL hy)).deriv
 theorem restartedSquareHeatBarrier_space_second_hasDerivAt
    {L τ M : ℝ} {f : ℝ → ℝ}
    (H : SquareHeatRestartDerivativeData L τ M f)
    {s x : ℝ} (hs0 : 0 < s) (hsL : s < L)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ =>
        Chemotaxis.PDE.ParabolicMaxPrinciple.dx
          (restartedSquareHeatBarrier τ M f) s y)
      (Real.exp (-M * (τ + s)) *
        (2 *
          (deriv (fun z : ℝ =>
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f z) x) ^ 2 +
          2 *
            Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
              (τ + s) f x *
            deriv (fun y : ℝ =>
              deriv (fun z : ℝ =>
                Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                  (τ + s) f z) y) x)) x := by
  let q : ℝ → ℝ :=
    fun y =>
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
        (τ + s) f y
  let qx : ℝ → ℝ := fun y => deriv q y
  have hq : HasDerivAt q (qx x) x := by
    simpa [q, qx] using
      (H.space_hasDerivAt hs0 hsL (Set.Ioo_subset_Icc_self hx))
  have hqx : HasDerivAt qx (deriv qx x) x := by
    simpa [q, qx] using H.space_second_hasDerivAt hs0 hsL hx
  have hmodel :
      HasDerivAt
        (fun y : ℝ =>
          Real.exp (-M * (τ + s)) * (2 * q y * qx y))
        (Real.exp (-M * (τ + s)) *
          (2 * (qx x) ^ 2 + 2 * q x * deriv qx x)) x := by
    have hconst :
        HasDerivAt (fun _y : ℝ => Real.exp (-M * (τ + s))) 0 x :=
      hasDerivAt_const x _
    have hprod : HasDerivAt (fun y : ℝ => 2 * q y * qx y)
        (2 * (qx x) ^ 2 + 2 * q x * deriv qx x) x := by
      refine (((hq.const_mul 2).mul hqx)).congr_deriv ?_
      ring
    refine (hconst.mul hprod).congr_deriv ?_
    ring
  refine hmodel.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  simp [Chemotaxis.PDE.ParabolicMaxPrinciple.dx,
    restartedSquareHeatBarrier_space_deriv_eq H hs0 hsL hyIcc, q, qx]
/-- Assemble the residual calculus identity on the restarted strip. -/
theorem restartedSquareHeatBarrier_calculus
    {L τ M : ℝ} {f : ℝ → ℝ} {B C : ℝ → ℝ → ℝ}
    (H : SquareHeatRestartDerivativeData L τ M f) :
    SquareHeatRestartCalculus L τ M f B C where
  residual_eq := by
    intro s x hs0 hsL hx
    let q : ℝ :=
      Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
        (τ + s) f x
    let qx : ℝ :=
      deriv (fun z : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
          (τ + s) f z) x
    let qxx : ℝ :=
      deriv (fun y : ℝ =>
        deriv (fun z : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + s) f z) y) x
    have htime :=
      restartedSquareHeatBarrier_time_hasDerivAt (M := M)
        (H.time_hasDerivAt hs0 hsL (Set.Ioo_subset_Icc_self hx))
    have hspace :=
      restartedSquareHeatBarrier_space_hasDerivAt (M := M)
        (H.space_hasDerivAt hs0 hsL (Set.Ioo_subset_Icc_self hx))
    have hsecond :=
      restartedSquareHeatBarrier_space_second_hasDerivAt H hs0 hsL hx
    have hheat :
        deriv (fun r : ℝ =>
          Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
            (τ + r) f x) s = qxx := by
      simpa [qxx] using H.heat_eq hs0 hsL hx
    have hsecond_deriv :
        deriv (fun z : ℝ =>
          deriv (fun y : ℝ => restartedSquareHeatBarrier τ M f s y) z) x =
          Real.exp (-M * (τ + s)) *
            (2 *
              (deriv (fun z : ℝ =>
                Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                  (τ + s) f z) x) ^ 2 +
              2 *
                Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                  (τ + s) f x *
                deriv (fun y : ℝ =>
                  deriv (fun z : ℝ =>
                    Chemotaxis.IntervalNeumannFullKernel.intervalFullSemigroupOperator
                      (τ + s) f z) y) x) := by
      simpa [Chemotaxis.PDE.ParabolicMaxPrinciple.dx] using hsecond.deriv
    rw [neumannLinearDriftResidual]
    rw [htime.deriv, hspace.deriv, hsecond_deriv, hheat]
    simp [restartedSquareHeatBarrier, restartTimeShift, squareHeatBarrier,
      squareHeatResidualCore, qxx]
    ring
theorem restarted_squareHeatBarrier_subsolution_residual_nonpos
    {L τ A D M : ℝ} {f : ℝ → ℝ} {B C : ℝ → ℝ → ℝ}
    (hcalc : SquareHeatRestartCalculus L τ M f B C)
    (hM : A ^ 2 / 2 + D ≤ M)
    (hB_bound :
      ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        |B (τ + s) x| ≤ A)
    (hC_neg_bound :
      ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
        -C (τ + s) x ≤ D) :
    ∀ s x, 0 < s → s < L → x ∈ Set.Ioo (0 : ℝ) 1 →
      neumannLinearDriftResidual
          (restartTimeShift τ B) (restartTimeShift τ C)
          (restartedSquareHeatBarrier τ M f) s x ≤ 0 := by
  intro s x hs0 hsL hx
  rw [hcalc.residual_eq s x hs0 hsL hx]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (squareHeatResidualCore_nonpos_of_bounds
      (hB_bound s x hs0 hsL hx) (hC_neg_bound s x hs0 hsL hx) hM)
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


