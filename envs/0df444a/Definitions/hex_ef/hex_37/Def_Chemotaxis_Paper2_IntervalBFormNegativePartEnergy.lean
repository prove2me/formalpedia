-- Prove2me | Definitions.hex_ef.hex_37.Def_Chemotaxis_Paper2_IntervalBFormNegativePartEnergy
-- name    : Chemotaxis_Paper2_IntervalBFormNegativePartEnergy
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:17.473823+00:00
-- url     : https://prove2.me/theorems/ef379738-88d6-5653-b5cd-c7f7174069c6
-- title:
--   Negative-part energy, flux cancellation, and scalar comparison
-- statement:
--   For a trajectory on $[0,1]$, let $U(t,\cdot)$ denote its spatial slice extended to the real line and set $U_-(t,x)=\max\{-U(t,x),0\}$. The negative-part energy, spatial dissipation, and test are
--   $$
--   E(t)=\int_0^1 U_-(t,x)^2\,dx,\qquad D(t)=\int_0^1 |\partial_x U_-(t,x)|^2\,dx,\qquad \phi_t(x)=-U_-(t,x).
--   $$
--   The bundle also defines the weak identity at a fixed time by equating the sum of the time derivative pairing with $\phi_t$ and the spatial gradient pairing with $\partial_x\phi_t$ to the truncated equation's source pairing with that test.
--
--   The auxiliary facts give $r_-=-r$ when $r\le 0$ and pointwise nonnegativity of the energy density. For any spatial slice and any candidate negative-part derivative that vanishes almost everywhere on the positive set of that slice, its product with the truncated chemotactic flux vanishes almost everywhere on $[0,1]$ and has integral zero. The truncated local logistic reaction $R$ satisfies $R(r)(-r_-)\le a r_-^2$ for every $r\in\mathbb R$, where $a$ is the linear growth coefficient. If the energy density at time $t$ is integrable and $E(t)=0$, then the slice is nonnegative almost everywhere. Separately, a scalar energy nonnegative for every $0<t\le T$ vanishes throughout that range if there exists one $K\ge 0$ such that $E(t)\le e^{K(t-s)}E(s)$ for every $0<s\le t\le T$ and if $E(s)\to 0$ as $s\to 0^+$.
--
--   The definitions specify the single weak test and the energy it measures. The auxiliary facts remove the truncated flux contribution, bound the reaction pairing from above, and turn a positive-time comparison with a zero right-hand trace into almost-everywhere nonnegativity without requiring a time derivative at zero.
-- source:
--   Chemotaxis/Paper2/IntervalBFormNegativePartEnergy.lean, lines 36-211, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_40.hex_01.Def_Chemotaxis_Paper2_IntervalBFormPositiveDatumNegPartCriterion
import Definitions.hex_48.hex_fa.Def_Chemotaxis_Paper2_IntervalBFormTruncatedSources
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology Set MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
/-- Lifted negative part of a spatial slice. -/
def negativePartLift (u : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun x => negativePart (intervalDomainLift u x)
/-- Squared L² negative-part energy over `[0,1]`. -/
def negativePartEnergy (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (negativePartLift (u t) x) ^ 2 ∂ intervalMeasure 1
/-- Spatial dissipation generated by testing with `-u_-`. -/
def negativePartDissipation (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (deriv (negativePartLift (u t)) x) ^ 2 ∂ intervalMeasure 1
/-- The exact negative-part test function `φ = -u_-`. -/
def negativePartTest (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ → ℝ :=
  fun x => -negativePartLift (u t) x
lemma negativePart_eq_neg_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    negativePart r = -r := by
  simp [negativePart, hr]
/-- A.e. disjoint-support cancellation for the faithful truncated flux.

Only the leading `positivePart u` factor matters.  On `{u ≤ 0}` it is zero;
on `{0 < u}` the weak derivative of `u_-` is zero by hypothesis. -/
lemma truncatedChemFluxLifted_mul_negDeriv_eq_zero_ae
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {duNeg : ℝ → ℝ}
    (hdu_zero_on_pos :
      ∀ᵐ x ∂intervalMeasure 1,
        0 < intervalDomainLift w x → duNeg x = 0) :
    (fun x => truncatedChemFluxLifted p w x * duNeg x)
      =ᵐ[intervalMeasure 1] fun _ => 0 := by
  filter_upwards [hdu_zero_on_pos] with x hx
  by_cases hpos : 0 < intervalDomainLift w x
  · simp [hx hpos]
  · have hpp :
        positivePart (intervalDomainLift w x) = 0 :=
      positivePart_eq_zero_of_nonpos (le_of_not_gt hpos)
    simp [truncatedChemFluxLifted, hpp]
/-- Integral cancellation for the faithful truncated flux. -/
theorem truncatedChemFluxLifted_mul_negDeriv_integral_eq_zero
    (p : CM2Params) {w : intervalDomainPoint → ℝ} {duNeg : ℝ → ℝ}
    (hdu_zero_on_pos :
      ∀ᵐ x ∂intervalMeasure 1,
        0 < intervalDomainLift w x → duNeg x = 0) :
    (∫ x, truncatedChemFluxLifted p w x * duNeg x
        ∂ intervalMeasure 1) = 0 := by
  rw [MeasureTheory.integral_congr_ae
    (truncatedChemFluxLifted_mul_negDeriv_eq_zero_ae
      (p := p) (w := w) hdu_zero_on_pos)]
  simp
/-- Scalar one-sided reaction estimate for the truncated logistic source. -/
lemma truncatedLogisticLocal_mul_neg_negativePart_le
    (p : CM2Params) (r : ℝ) :
    truncatedLogisticLocal p r * (-negativePart r)
      ≤ p.a * (negativePart r) ^ 2 := by
  by_cases hpos : 0 < r
  · have hneg : negativePart r = 0 :=
      negativePart_eq_zero_of_nonneg hpos.le
    simp [hneg]
  · have hr : r ≤ 0 := le_of_not_gt hpos
    have hpospart : positivePart r = 0 :=
      positivePart_eq_zero_of_nonpos hr
    have hneg : negativePart r = -r :=
      negativePart_eq_neg_of_nonpos hr
    have hα_ne : p.α ≠ 0 := ne_of_gt p.hα
    simp only [truncatedLogisticLocal, hpospart, hneg, Real.zero_rpow hα_ne,
      mul_zero, sub_zero, neg_neg, neg_sq]
    have hEq : r * p.a * r = p.a * r ^ 2 := by ring
    rw [hEq]
/-- Pointwise nonnegativity of the negative-part energy density. -/
lemma negativePartEnergyDensity_nonneg
    (u : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) :
    0 ≤ (negativePartLift (u t) x) ^ 2 := by
  exact sq_nonneg _
/-- If the negative-part energy vanishes, then the lifted slice is nonnegative
a.e.  This is the L² conclusion before upgrading to a continuous representative. -/
theorem ae_nonneg_of_negativePartEnergy_eq_zero
    {u : ℝ → intervalDomainPoint → ℝ} {t : ℝ}
    (hint :
      Integrable (fun x => (negativePartLift (u t) x) ^ 2)
        (intervalMeasure 1))
    (hzero : negativePartEnergy u t = 0) :
    ∀ᵐ x ∂ intervalMeasure 1, 0 ≤ intervalDomainLift (u t) x := by
  have hnn :
      0 ≤ᵐ[intervalMeasure 1]
        fun x => (negativePartLift (u t) x) ^ 2 :=
    Eventually.of_forall fun x => negativePartEnergyDensity_nonneg u t x
  have hsq_zero :
      (fun x => (negativePartLift (u t) x) ^ 2)
        =ᵐ[intervalMeasure 1] fun _ => 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hzero
  filter_upwards [hsq_zero] with x hx
  have hneg_zero : negativePart (intervalDomainLift (u t) x) = 0 := by
    have hx' : (negativePartLift (u t) x) ^ 2 = 0 := by simpa using hx
    exact sq_eq_zero_iff.mp hx'
  exact negativePart_eq_zero_iff.mp hneg_zero
/-- Positive-time scalar Gronwall-to-zero package.

This avoids any derivative requirement at `t = 0`: the Gronwall estimate is
only used from positive `s` to `t`, and the initial trace is the limit
`E(s) → 0` as `s → 0+`. -/
theorem energy_eq_zero_of_positive_time_gronwall
    {T : ℝ} {E : ℝ → ℝ}
    (hE_nonneg : ∀ t, 0 < t → t ≤ T → 0 ≤ E t)
    (hgronwall :
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ s t, 0 < s → s ≤ t → t ≤ T →
          E t ≤ E s * Real.exp (K * (t - s)))
    (hinit :
      ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → s < T →
        E s < ε) :
    ∀ t, 0 < t → t ≤ T → E t = 0 := by
  intro t ht0 htT
  have hEt_nonneg : 0 ≤ E t := hE_nonneg t ht0 htT
  by_contra hEt_ne
  have hEt_pos : 0 < E t := lt_of_le_of_ne hEt_nonneg (Ne.symm hEt_ne)
  rcases hgronwall with ⟨K, hK_nonneg, hG⟩
  have hExp_pos : 0 < Real.exp (K * t) := Real.exp_pos _
  let ε : ℝ := E t / (2 * Real.exp (K * t))
  have hε_pos : 0 < ε :=
    div_pos hEt_pos (mul_pos (by norm_num) hExp_pos)
  rcases hinit ε hε_pos with ⟨δ, hδ_pos, hδ⟩
  let s : ℝ := min (δ / 2) (t / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_lt_δ : s < δ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_lt_t : s < t :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hs_le_t : s ≤ t := le_of_lt hs_lt_t
  have hsT : s < T := lt_of_lt_of_le hs_lt_t htT
  have hEs_nonneg : 0 ≤ E s := hE_nonneg s hs_pos hsT.le
  have hEs_lt : E s < ε := hδ s hs_pos hs_lt_δ hsT
  have hExp_le : Real.exp (K * (t - s)) ≤ Real.exp (K * t) := by
    apply Real.exp_le_exp.mpr
    have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
    nlinarith [mul_nonneg hK_nonneg hs_nonneg]
  have hEt_le := hG s t hs_pos hs_le_t htT
  have hEt_lt :
      E t < ε * Real.exp (K * t) := by
    calc
      E t ≤ E s * Real.exp (K * (t - s)) := hEt_le
      _ ≤ E s * Real.exp (K * t) :=
        mul_le_mul_of_nonneg_left hExp_le hEs_nonneg
      _ < ε * Real.exp (K * t) :=
        mul_lt_mul_of_pos_right hEs_lt hExp_pos
  have hhalf :
      ε * Real.exp (K * t) = E t / 2 := by
    dsimp [ε]
    field_simp [Real.exp_ne_zero (K * t)]
  have : E t < E t / 2 := by simpa [hhalf] using hEt_lt
  nlinarith
/-- The exact weak identity after inserting the test `φ = -u_-`. -/
def NegativePartWeakTestIdentityAt
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : Prop :=
  (∫ x,
      intervalDomainLift
          (fun z : intervalDomainPoint =>
            intervalDomain.timeDeriv u t z) x * negativePartTest u t x
      ∂ intervalMeasure 1)
    + (∫ x,
        deriv (intervalDomainLift (u t)) x * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
    =
    p.χ₀ *
      (∫ x,
        truncatedChemFluxLifted p (u t) x
          * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1)
    + (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
        ∂ intervalMeasure 1)
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


