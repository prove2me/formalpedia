-- Prove2me | Definitions.hex_b7.hex_6a.Def_Chemotaxis_Paper3_IntervalDomainWeakWindowStrongSmoothing
-- name    : Chemotaxis_Paper3_IntervalDomainWeakWindowStrongSmoothing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:07.28011+00:00
-- url     : https://prove2.me/theorems/b76a1d3a-3e77-5810-90c5-10bb9c4cbbc4
-- title:
--   Coefficient control and a strong norm bound for weak restart windows
-- statement:
--   For the classical chemotaxis system with $m=1$ on the unit interval, the auxiliary estimates control the unweighted $\ell^2$ norm of the population perturbation coefficients by the spatial supremum distance from equilibrium at each admissible time in a weak restart window. The finite horizon estimate requires compatibility of the window with the solution horizon. The global version assumes a global classical solution, $\delta\geq 0$, and $r\in[0,T]$. The definition introduces a target bound of the form
--   $$
--   M=1+2C(T/4)^{-\rho}+BK,
--   $$
--   where $C$ is the linear strong smoothing constant, $B$ is the nonlinear $L^2$ constant, and $K$ denotes the restarted kernel factor. For a constant equilibrium, $M>0$ when $T>0$, the spectral gap parameter is positive, and $0<\rho<1$. The exact coefficient inequality, the finite horizon compatibility condition, and the full kernel factor are not visible in the displayed statements.
--
--   The coefficient estimates transfer weak spatial control to the Fourier coefficient space. The positive constant is the designated strong norm ceiling at the window target.
-- source:
--   Chemotaxis/Paper3/IntervalDomainWeakWindowStrongSmoothing.lean, lines 21-135, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_24.hex_5e.Def_Chemotaxis_Paper3_IntervalDomainLinearizedNormSmoothing
import Definitions.hex_2a.hex_d4.Def_Chemotaxis_Paper3_IntervalDomainWeakWindowNonlinearL2
import Definitions.hex_5a.hex_1c.Def_Chemotaxis_Paper3_StrongExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.PDE
open Chemotaxis.PDE.FractionalPower
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every weak-window slice has unweighted coefficient norm controlled by its
physical sup distance from equilibrium. -/
theorem weakRestart_perturbationCoeff_L2_of_solution
    {p : CM2Params} {uStar T delta r H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainWeakSupRestartWindowData p uStar T delta u)
    (hm : p.m = 1)
    (hsol : IsPaper2ClassicalSolution intervalDomain p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hr : r ∈ Set.Icc (0 : ℝ) T) :
    Summable (fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r)) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r))) ≤ 8 * delta := by
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  let hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one
    p hm hsol
  have ht : D.a + r ∈ Set.Ioo (0 : ℝ) H := by
    constructor
    · linarith [D.a_pos, hr.1]
    · exact lt_of_le_of_lt (by linarith [hr.2]) haTH
  have hclose : ∀ x : intervalDomainPoint,
      |u (D.a + r) x - uStar| ≤ 4 * delta := by
    have hmildEq := congrFun D.mild_u r
    have htrajEq := intervalDomainRestartTrajectory_eq
      (a := D.a) (h := T) (u := u) hr
    intro x
    have hc := D.close r hr.1 hr.2 x
    rw [hmildEq, htrajEq] at hc
    exact hc
  let phi : ℝ → ℝ := fun x => intervalDomainLift (u (D.a + r)) x - uStar
  have hphiCont : ContinuousOn phi (Set.Icc (0 : ℝ) 1) := by
    dsimp [phi]
    exact ((hsol.regularity.2.2.2.2.1 (D.a + r) ht).1.1.continuousOn).sub
      continuousOn_const
  have hphiMeas : AEStronglyMeasurable phi (intervalMeasure 1) :=
    (BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont).1
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1, |phi x| ≤ 4 * delta := by
    intro x hx
    dsimp [phi]
    rw [show intervalDomainLift (u (D.a + r)) x =
        u (D.a + r) ⟨x, hx⟩ by simp [intervalDomainLift, hx]]
    exact hclose ⟨x, hx⟩
  rcases cosineCoeffs_l2_norm_le_of_pointwise_abs_bound
      (mul_nonneg (by norm_num) hdelta) hphiMeas hpoint with
    ⟨hsum, hnorm⟩
  constructor
  · simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsum
  · unfold coeffL2Norm coeffL2Energy
    have hnorm' := hnorm.trans_eq (by ring : 2 * (4 * delta) = 8 * delta)
    simpa [intervalDomainPerturbationCosineCoeff, phi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] using hnorm'
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global-orbit wrapper for the finite-horizon coefficient estimate. -/
theorem weakRestart_perturbationCoeff_L2
    {p : CM2Params} {uStar T delta r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainWeakSupRestartWindowData p uStar T delta u)
    (hm : p.m = 1)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hdelta : 0 ≤ delta) (hr : r ∈ Set.Icc (0 : ℝ) T) :
    Summable (fun n : ℕ =>
      ‖intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r)) n‖ ^ 2) ∧
      coeffL2Norm (intervalDomainPerturbationCosineCoeff
        uStar (u (D.a + r))) ≤ 8 * delta := by
  let H : ℝ := D.a + T + 1
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have hH : 0 < H := by dsimp [H]; linarith [D.a_pos, hT]
  have haTH : D.a + T < H := by dsimp [H]; linarith
  exact weakRestart_perturbationCoeff_L2_of_solution D hm
    (hglobal H hH) haTH hdelta hr
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A fixed high-strong-norm ceiling at the weak window target. -/
def paper3WeakWindowStrongSmoothingBound
    (p : CM2Params) (uStar vStar T gap rho : ℝ)
    (heq : Paper3ConstantEquilibrium p uStar vStar) : ℝ :=
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap rho
  let B := paper3WeakWindowNonlinearL2Constant p uStar vStar T heq
  1 + 2 * C * (T / 4) ^ (-rho) +
    B * restartedKernelMassPositive C rho (gap / 2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3WeakWindowStrongSmoothingBound_pos
    (p : CM2Params) {uStar vStar T gap rho : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hgap : 0 < gap) (hrho : 0 < rho)
    (hrho1 : rho < 1) :
    0 < paper3WeakWindowStrongSmoothingBound
      p uStar vStar T gap rho heq := by
  let C := unitIntervalLinearizedStrongSmoothingConstant
    p uStar vStar gap rho
  let B := paper3WeakWindowNonlinearL2Constant p uStar vStar T heq
  have hC : 0 ≤ C := by
    simpa [C] using
      (unitIntervalLinearizedStrongSmoothingConstant_pos p hgap hrho).le
  have hB : 0 ≤ B := by
    simpa [B] using paper3WeakWindowNonlinearL2Constant_nonneg p heq hT
  have hmass : 0 ≤ restartedKernelMassPositive C rho (gap / 2) := by
    unfold restartedKernelMassPositive
    exact mul_nonneg hC (add_nonneg
      (one_div_nonneg.mpr (by linarith))
      (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ gap / 2) _)
        (Real.Gamma_pos_of_pos (by linarith)).le))
  have hterm1 : 0 ≤ 2 * C * (T / 4) ^ (-rho) :=
    mul_nonneg (mul_nonneg (by norm_num) hC)
      (Real.rpow_nonneg (by linarith : 0 ≤ T / 4) _)
  have hterm2 : 0 ≤ B * restartedKernelMassPositive C rho (gap / 2) :=
    mul_nonneg hB hmass
  unfold paper3WeakWindowStrongSmoothingBound
  dsimp only
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one hterm1) hterm2
end
end Chemotaxis.Paper3
end


