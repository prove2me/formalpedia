-- Prove2me | Definitions.hex_82.hex_37.Def_Chemotaxis_Paper1_WholeLineCauchyClassicalSolution
-- name    : Chemotaxis_Paper1_WholeLineCauchyClassicalSolution
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:16:46.059729+00:00
-- url     : https://prove2.me/theorems/82378dec-8bfc-54b1-bacc-359d576851ea
-- title:
--   Classical realization of the whole-line Cauchy solution
-- statement:
--   Let $M\ge0$ and $T>0$. Take bounded uniformly continuous initial data on $\mathbb R$, require the contraction bound on $[0,T]$ to be strictly less than one, and take $0<\theta<1$ and $\eta>0$ with $\eta(1+\theta)<\theta$. On a physical strip, where $0\le u\le M$, the canonical mild population $u$ and the bounded elliptic response $v$ obtained from each time slice satisfy the original system classically at positive times in the strip.
--   $$
--   \begin{aligned}
--    u_t&=u_{xx}-\chi\,\partial_x(u^m v_x)+u(1-u^\alpha),\\
--    0&=v_{xx}-v+u^\gamma.
--   \end{aligned}
--   $$
--   The spatial domain is $\mathbb R$, with no spatial boundary conditions, and the population has initial trace $u(0,\cdot)=u_0$.
--
--   The result identifies the integral fixed point with a solution satisfying the parabolic and elliptic equations pointwise at positive times on the same strip.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyClassicalSolution.lean, lines 45-121, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e9.hex_59.Def_Chemotaxis_Paper1_WholeLineCauchyTimeRegularity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- On every physical construction strip, the canonical population and its
frozen elliptic resolver form a classical solution of the original system. -/
theorem wholeLineCauchyBUCMildFixedPoint_isClassicalSolution
    (p : CMParams) {M T theta eta : ℝ}
    (hM : 0 ≤ M) (hT : 0 < T)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (htheta0 : 0 < theta) (htheta1 : theta < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1)
    (hrel : eta * (1 + theta) < theta)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ y,
      (wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall z).1 y ∈
        Set.Icc (0 : ℝ) M) :
    let U := wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun t x =>
      (wholeLineBUCTrajectoryExtend hT.le U t).1 x
    let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
    IsClassicalSolution p T u v := by
  dsimp only
  let U : WholeLineBUCTrajectory T :=
    wholeLineCauchyBUCMildFixedPoint p hM hT.le u₀ hsmall
  let u : ℝ → ℝ → ℝ := fun t x =>
    (wholeLineBUCTrajectoryExtend hT.le U t).1 x
  let v : ℝ → ℝ → ℝ := fun t => frozenElliptic p (u t)
  refine
    { hT := hT
      u_smooth := ?_
      v_smooth := ?_
      pde_u := ?_
      pde_v := ?_ }
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    constructor
    · simpa [u, U] using
        (wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt
          p hM hT.le u₀ hsmall ht htT htheta0 htheta1
            heta0 heta1 hrel hstrip x).differentiableAt
    · have hspace :=
        (wholeLineCauchyBUCMildFixedPoint_spatial_hasDerivAt_positive
          p hM hT.le u₀ hsmall zt ht x).differentiableAt
      change DifferentiableAt ℝ
        (fun y : ℝ => (wholeLineBUCTrajectoryExtend hT.le U t).1 y) x
      rw [hext]
      exact hspace
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    have huC : IsCUnifBdd (u t) := by
      simpa [u, hext] using WholeLineBUC.isCUnifBdd (U zt)
    have hu0 : ∀ y, 0 ≤ u t y := by
      intro y
      simpa [u, hext] using (hstrip zt y).1
    exact frozenElliptic_differentiable p huC hu0 x
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    have hpde :=
      (wholeLineCauchyBUCMildFixedPoint_physical_pde_hasDerivAt
        p hM hT.le u₀ hsmall ht htT htheta0 htheta1
          heta0 heta1 hrel hstrip x).deriv
    have hsimpa := hpde
    simp only [wholeLineLogisticSource, reactionFun, hext, iteratedDeriv_succ, iteratedDeriv_zero,
               U, zt] at hsimpa ⊢; exact hsimpa
  · intro t x ht htT
    let zt : Set.Icc (0 : ℝ) T := ⟨t, ht.le, htT.le⟩
    have hext : wholeLineBUCTrajectoryExtend hT.le U t = U zt :=
      wholeLineBUCTrajectoryExtend_eq hT.le U zt.2
    have huC : IsCUnifBdd (u t) := by
      simpa [u, hext] using WholeLineBUC.isCUnifBdd (U zt)
    have hu0 : ∀ y, 0 ≤ u t y := by
      intro y
      simpa [u, hext] using (hstrip zt y).1
    exact frozenElliptic_ode p huC hu0 x
end Chemotaxis.Paper1
end
end


