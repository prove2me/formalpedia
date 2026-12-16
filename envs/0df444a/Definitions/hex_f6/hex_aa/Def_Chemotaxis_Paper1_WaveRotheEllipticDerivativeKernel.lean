-- Prove2me | Definitions.hex_f6.hex_aa.Def_Chemotaxis_Paper1_WaveRotheEllipticDerivativeKernel
-- name    : Chemotaxis_Paper1_WaveRotheEllipticDerivativeKernel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:05:35.727676+00:00
-- url     : https://prove2.me/theorems/f6aa2e3c-3aba-56eb-bdc7-329c67db3bf9
-- title:
--   Derivative kernel for the frozen elliptic drift
-- statement:
--   The collection defines the shifted derivative kernel on $\mathbb R$.
--   $$
--   D(t)=\begin{cases}-e^{-t}&t\ge0,\\ e^t&t<0.\end{cases}
--   $$
--   The two-variable derivative kernel at $x,y\in\mathbb R$ equals $D(x-y)$. Auxiliary facts give $|D(t)|\le e^{-|t|}$ for every $t\in\mathbb R$, integrability of $D$ on $\mathbb R$, and continuity of $x\mapsto\int_{\mathbb R}D(x-y)g(y)\,dy$ for every bounded continuous $g$ on $\mathbb R$. The convolution with the elliptic normalization factor $1/2$ is likewise continuous.
--
--   These facts supply continuity of the derivative of the frozen elliptic field for every bounded, continuous, nonnegative profile on $\mathbb R$.
-- source:
--   Chemotaxis/Paper1/WaveRotheEllipticDerivativeKernel.lean, lines 36-149, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c2.hex_45.Def_Chemotaxis_Paper1_WaveFrozenEllipticDep
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The shift form of the derivative kernel:
`D(t) = if 0 ≤ t then -e^{-t} else e^{t}`. -/
def frozenEllipticDerivKernelShift (t : ℝ) : ℝ :=
  if 0 ≤ t then -Real.exp (-t) else Real.exp t
theorem frozenEllipticDerivKernel_eq_shift (x y : ℝ) :
    frozenEllipticDerivKernel x y = frozenEllipticDerivKernelShift (x - y) := by
  unfold frozenEllipticDerivKernel frozenEllipticDerivKernelShift
  by_cases hyx : y ≤ x
  · have h0 : (0 : ℝ) ≤ x - y := by linarith
    simp only [hyx, if_true, h0]
  · have hx : x < y := lt_of_not_ge hyx
    have h0 : ¬ (0 : ℝ) ≤ x - y := by simp; linarith
    simp only [hyx, if_false, h0, if_false]
    congr 1; ring
theorem frozenEllipticDerivKernelShift_abs_le (t : ℝ) :
    |frozenEllipticDerivKernelShift t| ≤ Real.exp (-|t|) := by
  unfold frozenEllipticDerivKernelShift
  by_cases ht : 0 ≤ t
  · simp only [ht, if_true]
    rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg ht]
  · simp only [ht, if_false]
    have htlt : t < 0 := lt_of_not_ge ht
    rw [abs_of_pos (Real.exp_pos _), abs_of_neg htlt]
    have : -(-t) = t := by ring
    rw [this]
/-- The shift kernel `D` is integrable (dominated by `e^{-|t|}`). -/
theorem frozenEllipticDerivKernelShift_integrable :
    Integrable frozenEllipticDerivKernelShift := by
  have hdom : Integrable (fun t : ℝ => Real.exp (-|0 - t|)) :=
    exp_neg_abs_sub_integrable 0
  have hdom' : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
    have heq : (fun t : ℝ => Real.exp (-|0 - t|)) = fun t : ℝ => Real.exp (-|t|) := by
      funext t; congr 2; rw [zero_sub, abs_neg]
    rwa [heq] at hdom
  have hmeas : AEStronglyMeasurable frozenEllipticDerivKernelShift volume := by
    have hpiece : StronglyMeasurable
        ((Set.Ici (0 : ℝ)).piecewise
          (fun t : ℝ => -Real.exp (-t))
          (fun t : ℝ => Real.exp t)) :=
      StronglyMeasurable.piecewise measurableSet_Ici
        (by fun_prop : Continuous fun t : ℝ => -Real.exp (-t)).stronglyMeasurable
        (by fun_prop : Continuous fun t : ℝ => Real.exp t).stronglyMeasurable
    refine hpiece.aestronglyMeasurable.congr ?_
    filter_upwards with t
    unfold frozenEllipticDerivKernelShift Set.piecewise
    simp only [Set.mem_Ici]
  refine Integrable.mono' hdom' hmeas (Filter.Eventually.of_forall (fun t => ?_))
  rw [Real.norm_eq_abs]
  exact frozenEllipticDerivKernelShift_abs_le t
/-- The convolution value `½ ∫ D(x−y)·g(y) dy` of the shift kernel against a
bounded-continuous `g` is continuous in `x` (continuity under the integral). -/
theorem deriv_kernel_conv_continuous {g : ℝ → ℝ} (hg : IsCUnifBdd g) :
    Continuous (fun x => ∫ y, frozenEllipticDerivKernelShift (x - y) * g y) := by
  rcases hg.2 with ⟨Mg, hMg⟩
  have hMg0 : 0 ≤ Mg := le_trans (abs_nonneg (g 0)) (hMg 0)
  -- change of variables: ∫ y, D(x−y) g y = ∫ z, D z · g(x−z)
  have hEq : (fun x => ∫ y, frozenEllipticDerivKernelShift (x - y) * g y)
      = fun x => ∫ z, frozenEllipticDerivKernelShift z * g (x - z) := by
    funext x
    have h := integral_sub_left_eq_self
      (fun z => frozenEllipticDerivKernelShift z * g (x - z)) (volume : Measure ℝ) x
    simp only [sub_sub_cancel] at h
    exact h
  rw [hEq]
  have hDint := frozenEllipticDerivKernelShift_integrable
  refine continuous_of_dominated
    (F := fun x z => frozenEllipticDerivKernelShift z * g (x - z))
    (bound := fun z => Real.exp (-|z|) * Mg) ?_ ?_ ?_ ?_
  · -- AE strong measurability in z for each x
    intro x
    have hg_cont : Continuous (fun z => g (x - z)) := hg.1.comp (by fun_prop)
    exact hDint.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable
  · -- pointwise bound by the x-independent dominator
    intro x
    refine Eventually.of_forall (fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (frozenEllipticDerivKernelShift_abs_le z) (hMg (x - z))
      (abs_nonneg _) (Real.exp_nonneg _)
  · -- the dominator is integrable
    have hexp : Integrable (fun z : ℝ => Real.exp (-|z|)) := by
      have hdom : Integrable (fun t : ℝ => Real.exp (-|0 - t|)) :=
        exp_neg_abs_sub_integrable 0
      have heq : (fun t : ℝ => Real.exp (-|0 - t|)) = fun t : ℝ => Real.exp (-|t|) := by
        funext t; congr 2; rw [zero_sub, abs_neg]
      rwa [heq] at hdom
    exact hexp.mul_const Mg
  · -- continuity in x for each fixed z
    refine Eventually.of_forall (fun z => ?_)
    exact continuous_const.mul (hg.1.comp (by fun_prop))
/-- **Item 1 (`hVcont`).**  The frozen elliptic drift derivative
`x ↦ deriv (frozenElliptic p u) x` is continuous, for any cunif-bounded
nonnegative profile `u`. -/
theorem frozenElliptic_deriv_continuous
    (p : CMParams) {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x) :
    Continuous (deriv (frozenElliptic p u)) := by
  have hg : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hrep : deriv (frozenElliptic p u)
      = fun x => 1 / 2 * ∫ y, frozenEllipticDerivKernelShift (x - y) * (u y) ^ p.γ := by
    funext x
    rw [frozenElliptic_deriv_eq_kernel_integral p hu hu_nonneg]
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun y => ?_)
    simp only []
    rw [frozenEllipticDerivKernel_eq_shift]
  rw [hrep]
  exact continuous_const.mul (deriv_kernel_conv_continuous hg)
end Chemotaxis.Paper1
end
end


