-- Prove2me | Definitions.hex_58.hex_9c.Def_Chemotaxis_Paper2_ChemMildInterchange
-- name    : Chemotaxis_Paper2_ChemMildInterchange
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:20:50.103079+00:00
-- url     : https://prove2.me/theorems/589c6efa-cda2-5775-8057-786ef5fb4013
-- title:
--   Measurability of second spatial derivatives for Neumann semigroup integrals
-- statement:
--   Let $H(\tau,z)$ be the real-line heat kernel, set equal to zero for $\tau\leq0$. Its second spatial derivative is given for all real $\tau$ and $z$ by
--   $$
--   \partial_z^2H(\tau,z)=
--   \begin{cases}
--   \dfrac{1}{2\tau}\left(\dfrac{z^2}{2\tau}-1\right)H(\tau,z), & \tau>0,\\
--   0, & \tau\leq0.
--   \end{cases}
--   $$
--   For every fixed real $t$ and every measurable $p\colon\mathbb R^2\to\mathbb R$, the map $(s,y)\mapsto (\partial_z^2H)(t-s,p(s,y))$ is jointly measurable. For fixed real $t$ and $x_0$, the reflected series
--   $$
--   \sum_{k\in\mathbb Z}(\partial_z^2H)(t-s,x_0-y+2k)
--   +\sum_{k\in\mathbb Z}(\partial_z^2H)(t-s,x_0+y+2k)
--   $$
--   is jointly measurable in $(s,y)$ and equals the second derivative in the first spatial variable of the Neumann kernel for $[0,1]$ whenever $t-s>0$. For $t>0$ and a jointly measurable source family $F$ with integrable and bounded spatial slices on $[0,1]$, the map $s\mapsto \partial_x^2[S_N(t-s)F(s,\cdot)](x_0)$ is almost everywhere strongly measurable for Lebesgue measure restricted to $(0,t]$.
--
--   These facts supply the time measurability of the second spatial derivative of the semigroup integrand by representing it as a spatial integral against the differentiated Neumann kernel.
-- source:
--   Chemotaxis/Paper2/ChemMildInterchange.lean, lines 71-214, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ed.hex_cf.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSDependentMeasurable
import Definitions.hex_ab.hex_b7.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSecondDerivLinfty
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
open Chemotaxis.IntervalDomain (intervalMeasure intervalSet intervalMeasure_univ_lt_top)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel heatKernel_of_nonpos
  intervalFullSemigroupOperator_hasDerivAt_deriv_fst measurable_tsum_int_of_summable
  latticeGaussianHessSummable deriv_deriv_heatKernel
  intervalFullSemigroupOperator_hasDerivAt_fst
  intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero
  hasDerivAt_deriv_intervalNeumannFullKernel_fst)
noncomputable section
namespace Chemotaxis.Paper2
/-- The heat-kernel second `x`-derivative as a GLOBAL closed form (all `t`, not just
`t>0`).  For `t ≤ 0` the kernel is identically zero so both sides vanish; for `t>0` this
is the committed `deriv_deriv_heatKernel`. -/
theorem deriv_deriv_heatKernel_global (t x : ℝ) :
    deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel t z) u) x =
      (1 / (2 * t)) * (x ^ 2 / (2 * t) - 1) * heatKernel t x := by
  rcases lt_or_ge 0 t with ht | ht
  · exact deriv_deriv_heatKernel ht x
  · have hzero : (fun z : ℝ => heatKernel t z) = fun _ : ℝ => (0 : ℝ) := by
      funext z; exact heatKernel_of_nonpos ht z
    have h1 : (fun u : ℝ => deriv (fun z : ℝ => heatKernel t z) u) = fun _ : ℝ => (0 : ℝ) := by
      funext u; rw [hzero, deriv_const]
    rw [h1, deriv_const, heatKernel_of_nonpos ht x, mul_zero]
/-- The `(s,y)`-dependent heat-kernel second spatial derivative
`(s,y) ↦ deriv (u ↦ deriv (z ↦ heatKernel (t−s) z) u) (p (s,y))` is jointly measurable for
any measurable affine argument `p` (via the global closed form). -/
theorem measurable_secondDeriv_heatKernel_comp {p : ℝ × ℝ → ℝ} (hp : Measurable p) (t : ℝ) :
    Measurable (fun w : ℝ × ℝ =>
      deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u) (p w)) := by
  have heq : (fun w : ℝ × ℝ =>
        deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u) (p w))
      = fun w : ℝ × ℝ =>
        (1 / (2 * (t - w.1))) * ((p w) ^ 2 / (2 * (t - w.1)) - 1)
          * heatKernel (t - w.1) (p w) := by
    funext w; exact deriv_deriv_heatKernel_global (t - w.1) (p w)
  rw [heq]
  unfold heatKernel
  fun_prop
/-- **Joint measurability of the full-kernel SECOND spatial derivative in `(s,y)`.**
For fixed `x₀`, `(s,y) ↦ (∑ₖ ∂²heat(t−s, x₀−y+2k)) + (∑ₖ ∂²heat(t−s, x₀+y+2k))` is
`Measurable`.  By `hasDerivAt_deriv_intervalNeumannFullKernel_fst`, for `t−s>0` this equals
`deriv (z ↦ deriv (w ↦ K_full(t−s, w, y)) z) x₀` (the second `x`-derivative).  Mirrors the
committed `deriv_intervalNeumannFullKernel_fst_s_dependent_measurable`. -/
theorem secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable (t x₀ : ℝ) :
    Measurable (fun w : ℝ × ℝ =>
      (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ - w.2 + 2 * (k : ℝ)))
        + (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ + w.2 + 2 * (k : ℝ)))) := by
  set g₁ : ℤ → ℝ × ℝ → ℝ :=
    fun k w => deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
      (x₀ - w.2 + 2 * (k : ℝ)) with hg₁_def
  set g₂ : ℤ → ℝ × ℝ → ℝ :=
    fun k w => deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
      (x₀ + w.2 + 2 * (k : ℝ)) with hg₂_def
  have hg₁_meas : ∀ k, Measurable (g₁ k) := fun k =>
    measurable_secondDeriv_heatKernel_comp (by fun_prop) t
  have hg₂_meas : ∀ k, Measurable (g₂ k) := fun k =>
    measurable_secondDeriv_heatKernel_comp (by fun_prop) t
  -- summability of the lattice second-derivative series (Gaussian Hessian majorant for
  -- `t−s>0`; all-zero for `t−s ≤ 0`).
  have hsum_aux : ∀ (z : ℝ) (w : ℝ × ℝ),
      Summable (fun k : ℤ =>
        deriv (fun u : ℝ => deriv (fun v : ℝ => heatKernel (t - w.1) v) u)
          (z + 2 * (k : ℝ))) := by
    intro z w
    rcases lt_or_ge 0 (t - w.1) with hτ | hτ
    · exact latticeGaussianHessSummable hτ z
    · have hz : (fun k : ℤ =>
          deriv (fun u : ℝ => deriv (fun v : ℝ => heatKernel (t - w.1) v) u)
            (z + 2 * (k : ℝ))) = fun _ : ℤ => (0 : ℝ) := by
        funext k
        have hzero : (fun v : ℝ => heatKernel (t - w.1) v) = fun _ : ℝ => (0 : ℝ) := by
          funext v; exact heatKernel_of_nonpos hτ v
        have h1 : (fun u : ℝ => deriv (fun v : ℝ => heatKernel (t - w.1) v) u)
            = fun _ : ℝ => (0 : ℝ) := by funext u; rw [hzero, deriv_const]
        rw [h1, deriv_const]
      rw [hz]; exact summable_zero
  have hg₁_sum : ∀ w, Summable (fun k : ℤ => g₁ k w) := fun w => hsum_aux (x₀ - w.2) w
  have hg₂_sum : ∀ w, Summable (fun k : ℤ => g₂ k w) := fun w => hsum_aux (x₀ + w.2) w
  exact (measurable_tsum_int_of_summable hg₁_meas hg₁_sum).add
    (measurable_tsum_int_of_summable hg₂_meas hg₂_sum)
/-- **Full-kernel second-order `hF'_meas` discharge.**  For `t>0`, joint measurability and
per-slice integrability/boundedness of `F`, the map
`s ↦ deriv (z ↦ deriv (w ↦ S(t−s)(F s) w) z) x₀` is `AEStronglyMeasurable` on
`volume.restrict (uIoc 0 t)`.  The operator second derivative is realised as the parametric
integral against the full-kernel SECOND spatial derivative via the committed second-order
semigroup DUI `intervalFullSemigroupOperator_hasDerivAt_deriv_fst`, whose `(s,y)`-joint
measurability is `secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable`; Fubini
concludes.  Mirrors the committed first-order
`intervalFullSemigroupOperator_s_dependent_deriv_aestronglyMeasurable_xZero`. -/
theorem intervalFullSemigroupOperator_s_dependent_secondDeriv_aestronglyMeasurable_xZero
    {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ → ℝ}
    (hF_ae : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)))
    (hF_int : ∀ s, Integrable (F s) (intervalMeasure 1))
    {C_source : ℝ} (hF_sup : ∀ s, ∀ y : ℝ, |F s y| ≤ C_source) (x₀ : ℝ) :
    AEStronglyMeasurable
      (fun s : ℝ =>
        deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator (t - s) (F s) w) z)
          x₀)
      (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
  -- the closed-form parametric-integral surrogate `D2(s)` against the kernel Hessian.
  set Kd2 : ℝ × ℝ → ℝ :=
    fun w =>
      (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ - w.2 + 2 * (k : ℝ)))
        + (∑' k : ℤ, deriv (fun u : ℝ => deriv (fun z : ℝ => heatKernel (t - w.1) z) u)
          (x₀ + w.2 + 2 * (k : ℝ))) with hKd2_def
  have hKd2_meas := secondDeriv_intervalNeumannFullKernel_fst_s_dependent_measurable t x₀
  set D2 : ℝ → ℝ := fun s => ∫ y, Kd2 (s, y) * F s y ∂(intervalMeasure 1) with hD2_def
  have hD2_aestrong : AEStronglyMeasurable D2 (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
    have hint_ae : AEStronglyMeasurable (fun w : ℝ × ℝ => Kd2 w * F w.1 w.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (intervalMeasure 1)) :=
      hKd2_meas.aestronglyMeasurable.mul hF_ae
    exact MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (μ := volume.restrict (Set.uIoc (0 : ℝ) t)) (ν := intervalMeasure 1)
      (f := fun w : ℝ × ℝ => Kd2 w * F w.1 w.2) hint_ae
  refine hD2_aestrong.congr ?_
  have huIoc_eq : Set.uIoc (0 : ℝ) t = Set.Ioc (0 : ℝ) t := Set.uIoc_of_le ht.le
  have hae_lt_t : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 t)), s < t := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    have hae_ne_t : ∀ᵐ s ∂volume, s ≠ t := by
      have heq : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp [eq_comm]
      rw [MeasureTheory.ae_iff, heq]; exact Real.volume_singleton
    filter_upwards [hae_ne_t] with s hsne hs
    rw [huIoc_eq] at hs
    exact lt_of_le_of_ne hs.2 hsne
  filter_upwards [hae_lt_t] with s hst
  have htms_pos : 0 < t - s := sub_pos.mpr hst
  -- operator second derivative = ∫ y, ∂ₓₓK_full(t−s, x₀, y) · F s y.
  have hOp2 :
      deriv (fun z : ℝ => deriv (fun w : ℝ => intervalFullSemigroupOperator (t - s) (F s) w) z) x₀
        = ∫ y, deriv (fun z : ℝ =>
            deriv (fun w : ℝ => intervalNeumannFullKernel (t - s) w y) z) x₀ * F s y
          ∂(intervalMeasure 1) :=
    (intervalFullSemigroupOperator_hasDerivAt_deriv_fst (t := t - s) htms_pos
      (f := F s) (hF_int s).aestronglyMeasurable (Cf := C_source) (hF_sup s) x₀).deriv
  rw [hOp2]
  -- identify the kernel Hessian with `Kd2 (s, ·)` via the lattice closed form.
  have hKfun : ∀ y : ℝ,
      deriv (fun z : ℝ => deriv (fun w : ℝ => intervalNeumannFullKernel (t - s) w y) z) x₀
        = Kd2 (s, y) := fun y =>
    (hasDerivAt_deriv_intervalNeumannFullKernel_fst
      htms_pos x₀ y).deriv
  simp only [hD2_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with y
  rw [hKfun y]
end Chemotaxis.Paper2
end
end


