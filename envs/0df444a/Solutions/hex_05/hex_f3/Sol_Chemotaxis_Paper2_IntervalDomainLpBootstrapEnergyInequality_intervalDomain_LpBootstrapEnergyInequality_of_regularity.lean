-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality.intervalDomain_LpBootstrapEnergyInequality_of_regularity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:54.034627+00:00
-- url     : https://prove2.me/submissions/e01847b5-388e-4e8d-8316-617440d50f90

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_2b.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainL2EnergyInequality
import Definitions.hex_d4.hex_37.Def_Chemotaxis_Paper2_IntervalDomainL2PDEIntegral
import Definitions.hex_86.hex_3b.Def_Chemotaxis_Paper2_IntervalDomainLpBootstrapEnergyInequality
import Definitions.hex_cd.hex_99.Def_Chemotaxis_Paper2_IntervalDomainLpTimeLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Theorems.hex_85.hex_67.Thm_Chemotaxis_Paper2_intervalDomain_lp_crossControl_of_regularity
import Theorems.hex_6a.hex_e1.Thm_Chemotaxis_Paper2_intervalDomain_lp_logisticIntegral_le_a_energy_of_regularity

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma AbstractLpBootstrapHypothesis.rho_pos
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    0 < rho :=
  h.1
lemma AbstractLpBootstrapHypothesis.p0_gt_threshold
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    max 1 (rho * N / 2) < p0 :=
  h.2.2.1
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Filter
open Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpMonotonicity
lemma rpow_le_one_add_rpow_of_nonneg_of_le
    {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hpq : p ≤ q) :
    a ^ p ≤ a ^ q + 1 := by
  by_cases ha_le_one : a ≤ 1
  · have hle_one : a ^ p ≤ 1 := Real.rpow_le_one ha ha_le_one hp
    have hq_nonneg : 0 ≤ a ^ q := Real.rpow_nonneg ha q
    linarith
  · have hone_le : 1 ≤ a := le_of_not_ge ha_le_one
    have hpq_pow : a ^ p ≤ a ^ q :=
      Real.rpow_le_rpow_of_exponent_le hone_le hpq
    linarith
end Chemotaxis.Paper2.IntervalDomainLpMonotonicity
end
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomain_leftEndpoint_mem_boundary :
    intervalDomainLeftEndpoint ∈ intervalDomain.boundary := by
  change intervalDomainLeftEndpoint.1 = 0 ∨ intervalDomainLeftEndpoint.1 = 1
  left
  rfl
theorem intervalDomain_rightEndpoint_mem_boundary :
    intervalDomainRightEndpoint ∈ intervalDomain.boundary := by
  change intervalDomainRightEndpoint.1 = 0 ∨ intervalDomainRightEndpoint.1 = 1
  right
  rfl
/-- The Neumann endpoint contribution vanishes when `f` genuinely satisfies the
Neumann boundary condition (one-sided derivative `0` at both endpoints). -/
theorem intervalDomain_neumannBoundaryTerm_eq_zero
    (test f : intervalDomain.Point → ℝ)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomainNeumannBoundaryTerm test f = 0 := by
  unfold intervalDomainNeumannBoundaryTerm
  rw [hNeuR, hNeuL]
  ring
/-- Conditional integration by parts on the interval after removing the
Neumann boundary term.

The hypothesis `hIBP` is the honest analytic frontier: it is the missing
spatial integration-by-parts theorem for the lifted interval functions.  This
theorem only discharges the boundary contribution, which is currently
formalized. -/
theorem intervalDomain_integrationByParts_neumann_of_boundary_identity
    (test f : intervalDomain.Point → ℝ)
    (hIBP :
      intervalDomain.integral
          (fun x => test x * intervalDomain.laplacian f x) =
        intervalDomainNeumannBoundaryTerm test f -
          intervalDomainDerivativePairIntegral test f)
    (hNeuR : intervalDomain.normalDeriv f intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv f intervalDomainLeftEndpoint = 0) :
    intervalDomain.integral
        (fun x => test x * intervalDomain.laplacian f x) =
      -(intervalDomainDerivativePairIntegral test f) := by
  rw [hIBP, intervalDomain_neumannBoundaryTerm_eq_zero test f hNeuR hNeuL]
  ring
/-- Conditional Lp energy identity in the form used by Paper 2 estimates.

The hypothesis `hLpTime` is the honest analytic frontier: it packages the
chain rule for `|u|^p` together with differentiation under the interval
integral. -/
theorem intervalDomain_lp_energy_identity_scaled_of_time_criterion
    {pExp T : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0)
    (hLpTime : ∀ t, 0 < t → t < T →
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        pExp * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t)) :
    ∀ t, 0 < t → t < T →
      (1 / pExp) *
          deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) := by
  intro t ht0 htT
  rw [hLpTime t ht0 htT]
  field_simp [hpExp]
/-- Multiplying the classical `u` PDE by the Lp weight is pointwise available
on the interior.  Moving this equality under the interval integral is a
separate analytic frontier because the PDE is stated on `inside`. -/
theorem intervalDomain_solution_lp_weighted_timeDeriv_eq_pde
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) {x : intervalDomain.Point}
    (hx : x ∈ intervalDomain.inside) :
    intervalDomainLpEnergyWeightedTimeTerm pExp u t x =
      |u t x| ^ (pExp - 2) * u t x *
        (intervalDomain.laplacian (u t) x
          - params.χ₀ * intervalDomain.chemotaxisDiv params (u t) (v t) x
          + u t x * (params.a - params.b * (u t x) ^ params.α)) := by
  unfold intervalDomainLpEnergyWeightedTimeTerm
  rw [hsol.pde_u ht0 htT hx]
/-- Exact conditional Lp energy balance after the Neumann boundary term has
been removed.

The three analytic frontiers are explicit:
* `hLpTime`: time chain rule and differentiation under the interval integral;
* `hPDEIntegral`: inserting the PDE into the weighted interval integral;
* `hIBP`: spatial integration by parts for the lifted interval functions. -/
theorem intervalDomain_lp_energy_balance_of_criteria
    {params : CM2Params} {T pExp t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0) (ht0 : 0 < t) (htT : t < T)
    (hLpTime : ∀ s, 0 < s → s < T →
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) s =
        pExp * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u s))
    (hPDEIntegral :
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
        intervalDomainLpDiffusionIntegral pExp u t -
          params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t)
    (hIBP :
      intervalDomainLpDiffusionIntegral pExp u t =
        intervalDomainNeumannBoundaryTerm
            (intervalDomainLpDiffusionTest pExp u t) (u t) -
          intervalDomainLpDiffusionDissipation pExp u t)
    (hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0) :
    (1 / pExp) *
        deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
      intervalDomainLpDiffusionDissipation pExp u t =
        -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t := by
  have htime :=
    intervalDomain_lp_energy_identity_scaled_of_time_criterion
      (pExp := pExp) (T := T) (u := u) hpExp hLpTime t ht0 htT
  have hIBP' :
      intervalDomain.integral
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              intervalDomain.laplacian (u t) x) =
        intervalDomainNeumannBoundaryTerm
            (intervalDomainLpDiffusionTest pExp u t) (u t) -
          intervalDomainDerivativePairIntegral
            (intervalDomainLpDiffusionTest pExp u t) (u t) := by
    simpa [intervalDomainLpDiffusionIntegral,
      intervalDomainLpDiffusionDissipation] using hIBP
  have hdiff :=
    intervalDomain_integrationByParts_neumann_of_boundary_identity
      (intervalDomainLpDiffusionTest pExp u t) (u t) hIBP' hNeuR hNeuL
  have hdiff_named :
      intervalDomainLpDiffusionIntegral pExp u t =
        -intervalDomainLpDiffusionDissipation pExp u t := by
    simpa [intervalDomainLpDiffusionIntegral,
      intervalDomainLpDiffusionDissipation] using hdiff
  calc
    (1 / pExp) *
          deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpDiffusionDissipation pExp u t
        = intervalDomain.integral
            (intervalDomainLpEnergyWeightedTimeTerm pExp u t) +
          intervalDomainLpDiffusionDissipation pExp u t := by
            rw [htime]
    _ =
        (intervalDomainLpDiffusionIntegral pExp u t -
            params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
            intervalDomainLpLogisticIntegral params pExp u t) +
          intervalDomainLpDiffusionDissipation pExp u t := by
            rw [hPDEIntegral]
    _ =
        -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t := by
            rw [hdiff_named]
            ring
/-- Conditional Lp energy inequality with chemotaxis controlled by the
cross-diffusion energy term.  `hDiffusionCoercive` is the remaining spatial
chain-rule/coercivity bridge from the derivative-pair dissipation to the
weighted gradient dissipation. -/
theorem intervalDomain_lp_energy_gradient_inequality_of_criteria
    {params : CM2Params} {T pExp A chiBound t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : pExp ≠ 0) (ht0 : 0 < t) (htT : t < T)
    (hLpTime : ∀ s, 0 < s → s < T →
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) s =
        pExp * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u s))
    (hPDEIntegral :
      intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
        intervalDomainLpDiffusionIntegral pExp u t -
          params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t)
    (hIBP :
      intervalDomainLpDiffusionIntegral pExp u t =
        intervalDomainNeumannBoundaryTerm
            (intervalDomainLpDiffusionTest pExp u t) (u t) -
          intervalDomainLpDiffusionDissipation pExp u t)
    (hNeuR : intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0)
    (hNeuL : intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0)
    (hDiffusionCoercive :
      A * intervalDomainLpWeightedGradientDissipation pExp u t ≤
        intervalDomainLpDiffusionDissipation pExp u t)
    (hCrossControl :
      -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t)) :
    (1 / pExp) *
        deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
      A * intervalDomainLpWeightedGradientDissipation pExp u t ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) +
          intervalDomainLpLogisticIntegral params pExp u t := by
  have hbalance :=
    intervalDomain_lp_energy_balance_of_criteria
      (params := params) (T := T) (pExp := pExp) (t := t)
      (u := u) (v := v) hpExp ht0 htT hLpTime hPDEIntegral hIBP hNeuR hNeuL
  calc
    (1 / pExp) *
          deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        A * intervalDomainLpWeightedGradientDissipation pExp u t
        ≤
          (1 / pExp) *
              deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
            intervalDomainLpDiffusionDissipation pExp u t := by
            linarith
    _ =
        -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
          intervalDomainLpLogisticIntegral params pExp u t := hbalance
    _ ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) +
          intervalDomainLpLogisticIntegral params pExp u t := by
          linarith
/-- A concrete Young-absorption coefficient: choosing
`eps = A / (2 * (chiBound + 1))` makes the scaled cross term at most half of
the available diffusion coefficient. -/
theorem intervalDomain_young_absorption_coefficient_half
    {A chiBound : ℝ} (hA : 0 < A) (hchiBound : 0 ≤ chiBound) :
    chiBound * (A / (2 * (chiBound + 1))) ≤ A / 2 := by
  have hchi1_pos : 0 < chiBound + 1 := by linarith
  have hden_pos : 0 < 2 * (chiBound + 1) := by positivity
  have hratio : chiBound / (chiBound + 1) ≤ 1 := by
    rw [div_le_one hchi1_pos]
    linarith
  have hA2_nonneg : 0 ≤ A / 2 := by positivity
  have heq :
      chiBound * (A / (2 * (chiBound + 1))) =
        (A / 2) * (chiBound / (chiBound + 1)) := by
    field_simp [ne_of_gt hchi1_pos, ne_of_gt hden_pos]
  calc
    chiBound * (A / (2 * (chiBound + 1)))
        = (A / 2) * (chiBound / (chiBound + 1)) := heq
    _ ≤ (A / 2) * 1 :=
        mul_le_mul_of_nonneg_left hratio hA2_nonneg
    _ = A / 2 := by ring
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end
end

section
open MeasureTheory Set
open scoped Topology Interval
namespace Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
/-- **Genuine spatial Neumann integration by parts** discharging the `hIBP`
frontier.  Given the `C²`-up-to-boundary regularity of the lifted interval
functions (right-derivatives in the interior, continuity of `lift test` and of
`deriv (lift f)` on `[0,1]`, interval-integrable derivatives) and the boundary
identification of `deriv (lift f)` at the endpoints with the genuine one-sided
`intervalDomainNormalDeriv`, the spatial integration-by-parts identity holds:

  `∫₀¹ test·Δf = intervalDomainNeumannBoundaryTerm test f − ∫₀¹ test'·f'`. -/
theorem intervalDomain_spatial_integrationByParts_identity
    (test f : intervalDomain.Point → ℝ)
    (htest_cont : ContinuousOn (intervalDomainLift test) (Set.Icc 0 1))
    (hf1_cont : ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc 0 1))
    (htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (intervalDomainLift test)
        (deriv (intervalDomainLift test) x) (Set.Ioi x) x)
    (hf_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift f))
        (deriv (deriv (intervalDomainLift f)) x) (Set.Ioi x) x)
    (htest1_int :
      IntervalIntegrable (deriv (intervalDomainLift test)) volume 0 1)
    (hf2_int :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1)
    (hbdryR :
      deriv (intervalDomainLift f) 1 =
        intervalDomain.normalDeriv f intervalDomainRightEndpoint)
    (hbdryL :
      deriv (intervalDomainLift f) 0 =
        intervalDomain.normalDeriv f intervalDomainLeftEndpoint) :
    intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
      intervalDomainNeumannBoundaryTerm test f -
        intervalDomainDerivativePairIntegral test f := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le h01
  -- Mathlib integration by parts (right-derivative form).
  have hIBP :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (u := intervalDomainLift test) (v := deriv (intervalDomainLift f))
      (u' := deriv (intervalDomainLift test))
      (v' := deriv (deriv (intervalDomainLift f)))
      (a := 0) (b := 1)
      (by rw [huIcc]; exact htest_cont)
      (by rw [huIcc]; exact hf1_cont)
      (by rw [min_eq_left h01, max_eq_right h01]; exact htest_deriv)
      (by rw [min_eq_left h01, max_eq_right h01]; exact hf_deriv2)
      htest1_int hf2_int
  -- LHS bridge: the domain integral of `test·Δf` is the parametric integral.
  have hLHS :
      intervalDomain.integral (fun x => test x * intervalDomain.laplacian f x) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift test y * deriv (deriv (intervalDomainLift f)) y := by
    change intervalDomainIntegral (fun x => test x * intervalDomainLaplacian f x) = _
    unfold intervalDomainIntegral
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := huIcc ▸ hy
    simp only [intervalDomainLift, intervalDomainLaplacian, dif_pos hy']
  -- Boundary bridge: the IBP boundary term is `intervalDomainNeumannBoundaryTerm`.
  have e1 : intervalDomainLift test 1 = test intervalDomainRightEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    rfl
  have e0 : intervalDomainLift test 0 = test intervalDomainLeftEndpoint := by
    simp only [intervalDomainLift,
      dif_pos (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    rfl
  have hbdry :
      intervalDomainLift test 1 * deriv (intervalDomainLift f) 1 -
          intervalDomainLift test 0 * deriv (intervalDomainLift f) 0 =
        intervalDomainNeumannBoundaryTerm test f := by
    unfold intervalDomainNeumannBoundaryTerm
    rw [hbdryR, hbdryL, e1, e0]
  -- Pair bridge: the remaining integral is the derivative-pair dissipation.
  have hPair :
      (∫ x in (0 : ℝ)..1,
          deriv (intervalDomainLift test) x * deriv (intervalDomainLift f) x) =
        intervalDomainDerivativePairIntegral test f := rfl
  rw [hLHS, hIBP, hbdry, hPair]
end Chemotaxis.Paper2.IntervalDomainEnergyStep
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- The lift of a pointwise product is the product of the lifts (everywhere on
`ℝ`). -/
theorem intervalDomainLift_mul (f g : intervalDomain.Point → ℝ) (y : ℝ) :
    intervalDomainLift (fun x => f x * g x) y
      = intervalDomainLift f y * intervalDomainLift g y := by
  unfold intervalDomainLift
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem intervalDomainPower_hasDerivAt_interior
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
      (intervalDomainPowerDeriv q u s y) s := by
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
  set x : intervalDomain.Point := ⟨y, hyIcc⟩ with hx
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r x := by
    intro r; simp [intervalDomainLift, hyIcc, hx]
  have hslice := intervalDomain_timeDeriv_isGenuine hsol (x := x) hy hs
  have hpow := hslice.rpow_const (p := q)
    (Or.inl (ne_of_gt (hsol.u_pos_prime hs.1 hs.2)))
  have hfun : (fun r : ℝ => (intervalDomainLift (u r) y) ^ q) =
      fun r : ℝ => (u r x) ^ q := by
    funext r; rw [hlift r]
  rw [hfun]
  unfold intervalDomainPowerDeriv
  rw [hlift s, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r x) from funext hlift]
  refine hpow.congr_deriv ?_
  change deriv (fun r : ℝ => u r x) s * q * u s x ^ (q - 1) =
    q * u s x ^ (q - 1) * deriv (fun r : ℝ => u r x) s
  ring
theorem intervalDomainPowerDeriv_continuousOn
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v) :
    ContinuousOn (Function.uncurry (intervalDomainPowerDeriv q u))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hne : ∀ z ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u z.1) z.2 ≠ 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨ht, hx⟩
    let x : intervalDomain.Point := ⟨z.2, hx⟩
    have hpos : 0 < u z.1 x :=
      hsol.u_pos_prime (x := x) ht.1 ht.2
    exact ne_of_gt (by simpa [intervalDomainLift, hx] using hpos)
  have hpow := hU.rpow_const (p := q - 1) (fun z hz => Or.inl (hne z hz))
  have hconst : ContinuousOn (fun _ : ℝ × ℝ => q)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_const
  have hprod := hconst.mul (hpow.mul hUt)
  refine hprod.congr ?_
  intro z hz
  simp [intervalDomainPowerDeriv, Function.uncurry]
  ring
theorem intervalDomainPower_continuousOn_timeSlice
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.Icc (0 : ℝ) 1) := by
  have hU := intervalDomain_continuousOn_timeSlice
    hsol.regularity.2.2.2.2.2.2.1 ht
  exact hU.rpow_const (fun y hy => Or.inl (ne_of_gt (by
    let x : intervalDomain.Point := ⟨y, hy⟩
    have hpos : 0 < u t x := hsol.u_pos_prime (x := x) ht.1 ht.2
    simpa [intervalDomainLift, hy] using hpos)))
theorem intervalDomainPowerEnergy_hasDerivAt
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) t := by
  obtain ⟨δ, hδ, hball, hIcc⟩ := exists_closedSlab_subset ht
  have hjoint := intervalDomainPowerDeriv_continuousOn (q := q) hsol
  have hslab := hjoint.mono (Set.prod_mono hIcc (le_refl _))
  have hslice := intervalDomain_continuousOn_timeSlice hjoint ht
  have hF'_meas : AEStronglyMeasurable
      (intervalDomainPowerDeriv q u t) intervalDomainInteriorMeasure :=
    (hslice.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF_int : IntervalIntegrable
      (fun y => (intervalDomainLift (u t) y) ^ q) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (zero_le_one)]
    exact intervalDomainPower_continuousOn_timeSlice (q := q) hsol ht
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun y => (intervalDomainLift (u s) y) ^ q)
        intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((intervalDomainPower_continuousOn_timeSlice (q := q) hsol hs).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨bound, hbound_int, h_bound⟩ :=
    exists_bound_of_continuousOn_slab hδ hslab
  have h_diff : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun r => (intervalDomainLift (u r) y) ^ q)
          (intervalDomainPowerDeriv q u s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall (fun y hy s hs =>
      intervalDomainPower_hasDerivAt_interior hsol hy (hball hs))
  exact intervalIntegral_hasDerivAt_time_of_local hδ hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
theorem intervalDomainPowerDeriv_integral_eq_timeTerm
    (q : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (t : ℝ) :
    (∫ y in (0 : ℝ)..1, intervalDomainPowerDeriv q u t y) =
      intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) := by
  change _ = intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  have hlift : ∀ r : ℝ, intervalDomainLift (u r) y = u r ⟨y, hy⟩ := by
    intro r; simp [intervalDomainLift, hy]
  unfold intervalDomainPowerDeriv
  rw [hlift t, show (fun r : ℝ => intervalDomainLift (u r) y) =
      (fun r : ℝ => u r ⟨y, hy⟩) from funext hlift]
  simp [intervalDomain, intervalDomainLift, hy]
theorem intervalDomainLpEnergy_eq_powerEnergy_of_pos
    {q t : ℝ} {u : ℝ → intervalDomain.Point → ℝ}
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomainLpEnergy q u t = intervalDomainPowerEnergy q u t := by
  unfold intervalDomainLpEnergy intervalDomainPowerEnergy
  change intervalDomainIntegral (fun x => |u t x| ^ q) = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  simp [intervalDomainLift, hy, abs_of_pos (hpos ⟨y, hy⟩)]
theorem intervalDomainPowerTimeTerm_eq_scaled_weighted
    (q t : ℝ) (u : ℝ → intervalDomain.Point → ℝ)
    (hpos : ∀ x : intervalDomain.Point, 0 < u t x) :
    intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x) =
      q * intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  change intervalDomainIntegral _ = q * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le (zero_le_one)] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hL : intervalDomainLift
      (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y =
      q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := by
    simp [intervalDomainLift, hy, x]
  have hR : intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y =
      intervalDomainLpEnergyWeightedTimeTerm q u t x := by
    simp [intervalDomainLift, hy, x]
  have hpow : (u t x) ^ (q - 2) * u t x = (u t x) ^ (q - 1) := by
    calc
      (u t x) ^ (q - 2) * u t x
          = (u t x) ^ (q - 2) * (u t x) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (u t x) ^ ((q - 2) + 1) := by
            rw [← Real.rpow_add (hpos x)]
      _ = (u t x) ^ (q - 1) := by ring_nf
  calc
    intervalDomainLift
        (fun z => q * (u t z) ^ (q - 1) * intervalDomain.timeDeriv u t z) y
        = q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x := hL
    _ = q * intervalDomainLpEnergyWeightedTimeTerm q u t x := by
        unfold intervalDomainLpEnergyWeightedTimeTerm
        rw [abs_of_pos (hpos x), ← hpow]
        ring
    _ = q * intervalDomainLift (intervalDomainLpEnergyWeightedTimeTerm q u t) y := by
        rw [hR]
theorem intervalDomain_lp_energy_hLpTime
    {p : CM2Params} {T q t : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    deriv (fun τ => intervalDomainLpEnergy q u τ) t =
      q * intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm q u t) := by
  have hplain0 := intervalDomainPowerEnergy_hasDerivAt (q := q) hsol ⟨ht0, htT⟩
  have hplain : HasDerivAt (fun s => intervalDomainPowerEnergy q u s)
      (intervalDomain.integral
        (fun x => q * (u t x) ^ (q - 1) * intervalDomain.timeDeriv u t x)) t :=
    hplain0.congr_deriv (intervalDomainPowerDeriv_integral_eq_timeTerm q u t)
  have heq : (fun s => intervalDomainLpEnergy q u s) =ᶠ[𝓝 t]
      fun s => intervalDomainPowerEnergy q u s := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, htT⟩] with s hs
    exact intervalDomainLpEnergy_eq_powerEnergy_of_pos
      (q := q) (u := u) (t := s)
      (fun x => hsol.u_pos_prime (x := x) hs.1 hs.2)
  have habs := heq.hasDerivAt_iff.mpr hplain
  rw [habs.deriv]
  exact intervalDomainPowerTimeTerm_eq_scaled_weighted q t u
    (fun x => hsol.u_pos_prime (x := x) ht0 htT)
theorem intervalDomain_lp_energy_hLpTime_criterion
    {p : CM2Params} {T q : ℝ} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v) :
    ∀ s, 0 < s → s < T →
      deriv (fun τ => intervalDomainLpEnergy q u τ) s =
        q * intervalDomain.integral
          (intervalDomainLpEnergyWeightedTimeTerm q u s) := by
  intro s hs0 hsT
  exact intervalDomain_lp_energy_hLpTime (q := q) hsol hs0 hsT
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
theorem intervalDomain_solution_lift_u_pos
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < intervalDomainLift (u t) y := by
  have hval :
      intervalDomainLift (u t) y = u t ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hval]
  exact hsol.u_pos_prime ht0 htT
theorem intervalDomainLpDiffusionTest_lift_eq_on_Icc
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    Set.EqOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (fun y =>
        (intervalDomainLift (u t) y) ^ (pExp - 2) *
          intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) := by
  intro y hy
  have hpos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomain.Point)) ht0 htT
  simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, abs_of_pos hpos]
theorem intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) := by
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hpow : ContDiffOn ℝ 2
      (fun y => (intervalDomainLift (u t) y) ^ (pExp - 2))
      (Set.Icc (0 : ℝ) 1) :=
    hCu.rpow_const_of_ne hne
  have hprod : ContDiffOn ℝ 2
      (fun y =>
        (intervalDomainLift (u t) y) ^ (pExp - 2) *
          intervalDomainLift (u t) y)
      (Set.Icc (0 : ℝ) 1) :=
    hpow.mul hCu
  exact hprod.congr
    (intervalDomainLpDiffusionTest_lift_eq_on_Icc hsol ht0 htT)
theorem intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn
    {f : intervalDomain.Point → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable
      (intervalDomainLift (fun x => intervalDomain.laplacian f x))
      volume 0 1 := by
  have hderiv2 :
      IntervalIntegrable (deriv (deriv (intervalDomainLift f))) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hf
  refine hderiv2.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by
      ext y
      simp
    rw [ae_iff, heq]
    exact Real.volume_singleton
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le zero_le_one] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  simp only [intervalDomainLift, hyIcc, dif_pos]
  change deriv (fun y => deriv (intervalDomainLift f) y) y =
    intervalDomainLaplacian f ⟨y, hyIcc⟩
  rfl
theorem intervalDomainLift_lp_diffusion_intervalIntegrable_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift
        (fun x =>
          intervalDomainLpDiffusionTest pExp u t x *
            intervalDomain.laplacian (u t) x))
      volume 0 1 := by
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have htest_cont : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact
      (intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
        hsol ht0 htT).continuousOn
  have hlap :
      IntervalIntegrable
        (intervalDomainLift (fun x => intervalDomain.laplacian (u t) x))
        volume 0 1 :=
    intervalDomainLift_laplacian_intervalIntegrable_of_contDiffOn hCu
  have hfun :
      intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              intervalDomain.laplacian (u t) x) =
        fun y =>
          intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
            intervalDomainLift
              (fun x => intervalDomain.laplacian (u t) x) y := by
    funext y
    exact intervalDomainLift_mul _ _ y
  rw [hfun]
  exact hlap.continuousOn_mul htest_cont
theorem intervalDomainLift_lp_chemotaxis_intervalIntegrable_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift
        (fun x =>
          intervalDomainLpDiffusionTest pExp u t x *
            intervalDomain.chemotaxisDiv params (u t) (v t) x))
      volume 0 1 := by
  have htest_cont : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact
      (intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
        hsol ht0 htT).continuousOn
  have hchem :
      IntervalIntegrable
        (intervalDomainLift
          (intervalDomain.chemotaxisDiv params (u t) (v t)))
        volume 0 1 :=
    intervalDomainLift_chemDiv_intervalIntegrable_of_regularity
      hsol ht0 htT
  have hfun :
      intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              intervalDomain.chemotaxisDiv params (u t) (v t) x) =
        fun y =>
          intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
            intervalDomainLift
              (intervalDomain.chemotaxisDiv params (u t) (v t)) y := by
    funext y
    exact intervalDomainLift_mul _ _ y
  rw [hfun]
  exact hchem.continuousOn_mul htest_cont
theorem intervalDomainLift_reaction_continuousOn_of_regularity
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn
      (intervalDomainLift
        (fun x =>
          u t x * (params.a - params.b * (u t x) ^ params.α)))
      (Set.uIcc (0 : ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hU : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    hCu.continuousOn
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hpow : ContinuousOn
      (fun y => (intervalDomainLift (u t) y) ^ params.α)
      (Set.Icc (0 : ℝ) 1) :=
    hU.rpow_const (fun y hy => Or.inl (hne y hy))
  have hcomp : ContinuousOn
      (fun y =>
        intervalDomainLift (u t) y *
          (params.a - params.b * (intervalDomainLift (u t) y) ^ params.α))
      (Set.Icc (0 : ℝ) 1) :=
    hU.mul (continuousOn_const.sub (continuousOn_const.mul hpow))
  refine hcomp.congr ?_
  intro y hy
  simp [intervalDomainLift, hy]
theorem intervalDomainLift_lp_logistic_intervalIntegrable_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift
        (fun x =>
          intervalDomainLpDiffusionTest pExp u t x *
            (u t x * (params.a - params.b * (u t x) ^ params.α))))
      volume 0 1 := by
  have htest_cont : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact
      (intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
        hsol ht0 htT).continuousOn
  have hreact_cont :=
    intervalDomainLift_reaction_continuousOn_of_regularity
      hsol ht0 htT
  have hreact_int :
      IntervalIntegrable
        (intervalDomainLift
          (fun x =>
            u t x * (params.a - params.b * (u t x) ^ params.α)))
        volume 0 1 :=
    hreact_cont.intervalIntegrable
  have hfun :
      intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              (u t x * (params.a - params.b * (u t x) ^ params.α))) =
        fun y =>
          intervalDomainLift (intervalDomainLpDiffusionTest pExp u t) y *
            intervalDomainLift
              (fun x =>
                u t x * (params.a - params.b * (u t x) ^ params.α)) y := by
    funext y
    exact intervalDomainLift_mul _ _ y
  rw [hfun]
  exact hreact_int.continuousOn_mul htest_cont
theorem intervalDomain_lp_energy_hPDEIntegral_of_integrable
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hA : IntervalIntegrable
        (intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              intervalDomain.laplacian (u t) x))
        volume 0 1)
    (hB : IntervalIntegrable
        (intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              intervalDomain.chemotaxisDiv params (u t) (v t) x))
        volume 0 1)
    (hC : IntervalIntegrable
        (intervalDomainLift
          (fun x =>
            intervalDomainLpDiffusionTest pExp u t x *
              (u t x * (params.a - params.b * (u t x) ^ params.α))))
        volume 0 1) :
    intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
      intervalDomainLpDiffusionIntegral pExp u t -
        params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
        intervalDomainLpLogisticIntegral params pExp u t := by
  classical
  have hAB : IntervalIntegrable
      (fun y =>
        intervalDomainLift
            (fun x =>
              intervalDomainLpDiffusionTest pExp u t x *
                intervalDomain.laplacian (u t) x) y -
          params.χ₀ * intervalDomainLift
            (fun x =>
              intervalDomainLpDiffusionTest pExp u t x *
                intervalDomain.chemotaxisDiv params (u t) (v t) x) y)
      volume 0 1 := hA.sub (hB.const_mul params.χ₀)
  have hcomb :
      (∫ y in (0 : ℝ)..1,
          (intervalDomainLift
              (fun x =>
                intervalDomainLpDiffusionTest pExp u t x *
                  intervalDomain.laplacian (u t) x) y -
            params.χ₀ * intervalDomainLift
              (fun x =>
                intervalDomainLpDiffusionTest pExp u t x *
                  intervalDomain.chemotaxisDiv params (u t) (v t) x) y +
            intervalDomainLift
              (fun x =>
                intervalDomainLpDiffusionTest pExp u t x *
                  (u t x *
                    (params.a - params.b * (u t x) ^ params.α))) y))
        = intervalDomainLpDiffusionIntegral pExp u t -
            params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
            intervalDomainLpLogisticIntegral params pExp u t := by
    rw [intervalIntegral.integral_add hAB hC,
      intervalIntegral.integral_sub hA (hB.const_mul params.χ₀),
      intervalIntegral.integral_const_mul]
    rfl
  rw [← hcomb]
  change intervalDomainIntegral (intervalDomainLpEnergyWeightedTimeTerm pExp u t)
    = _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
    have heq : {y : ℝ | ¬ y ≠ 1} = {(1 : ℝ)} := by
      ext y
      simp
    rw [ae_iff, heq]
    exact Real.volume_singleton
  filter_upwards [hne1] with y hyne hymem
  rw [Set.uIoc_of_le zero_le_one] at hymem
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hymem.1, lt_of_le_of_ne hymem.2 hyne⟩
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
  have hxin : (⟨y, hyIcc⟩ : intervalDomain.Point) ∈ intervalDomain.inside :=
    hyIoo
  have hpde :=
    intervalDomain_solution_lp_weighted_timeDeriv_eq_pde
      (pExp := pExp) hsol ht0 htT hxin
  have hlift : ∀ f : intervalDomain.Point → ℝ,
      intervalDomainLift f y = f ⟨y, hyIcc⟩ := by
    intro f
    simp [intervalDomainLift, hyIcc]
  have hlift' : ∀ f : intervalDomainPoint → ℝ,
      intervalDomainLift f y = f ⟨y, hyIcc⟩ := by
    intro f
    simp [intervalDomainLift, hyIcc]
  simp only [hlift, hlift']
  rw [hpde]
  simp [intervalDomainLpDiffusionTest]
  ring_nf
theorem intervalDomain_lp_energy_hPDEIntegral_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral (intervalDomainLpEnergyWeightedTimeTerm pExp u t) =
      intervalDomainLpDiffusionIntegral pExp u t -
        params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t +
        intervalDomainLpLogisticIntegral params pExp u t :=
  intervalDomain_lp_energy_hPDEIntegral_of_integrable hsol ht0 htT
    (intervalDomainLift_lp_diffusion_intervalIntegrable_of_regularity
      hsol ht0 htT)
    (intervalDomainLift_lp_chemotaxis_intervalIntegrable_of_regularity
      hsol ht0 htT)
    (intervalDomainLift_lp_logistic_intervalIntegrable_of_regularity
      hsol ht0 htT)
theorem intervalDomain_solution_derivWithin_u_left_zero
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
  have hset : (Set.Ici (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun h0 => ⟨h0, le_of_lt hx⟩, fun h => h.1⟩
  have hN := (hsol.neumann ht0 htT intervalDomain_leftEndpoint_mem_boundary).1
  have hNeq :
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint =
        derivWithin (intervalDomainLift (u t)) (Set.Ici (0 : ℝ)) 0 := by
    change intervalDomainNormalDeriv (u t) intervalDomainLeftEndpoint = _
    unfold intervalDomainNormalDeriv
    rw [if_pos (show (intervalDomainLeftEndpoint : intervalDomainPoint).1 = 0
      from rfl)]
  rw [hNeq, derivWithin_congr_set hset] at hN
  exact hN
theorem intervalDomain_solution_derivWithin_u_right_zero
    {params : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
  have hset : (Set.Iic (1 : ℝ)) =ᶠ[𝓝 (1 : ℝ)] Set.Icc (0 : ℝ) 1 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp only [eq_iff_iff]
    exact ⟨fun h1 => ⟨le_of_lt hx, h1⟩, fun h => h.2⟩
  have hN := (hsol.neumann ht0 htT intervalDomain_rightEndpoint_mem_boundary).1
  have hNeq :
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint =
        derivWithin (intervalDomainLift (u t)) (Set.Iic (1 : ℝ)) 1 := by
    change intervalDomainNormalDeriv (u t) intervalDomainRightEndpoint = _
    unfold intervalDomainNormalDeriv
    rw [if_neg (show ¬ (intervalDomainRightEndpoint : intervalDomainPoint).1 = 0
        by norm_num [intervalDomainRightEndpoint]),
      if_pos (show (intervalDomainRightEndpoint : intervalDomainPoint).1 = 1
        from rfl)]
  rw [hNeq, derivWithin_congr_set hset] at hN
  exact hN
theorem intervalDomain_lp_energy_hIBP_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionIntegral pExp u t =
      intervalDomainNeumannBoundaryTerm
          (intervalDomainLpDiffusionTest pExp u t) (u t) -
        intervalDomainLpDiffusionDissipation pExp u t := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have htestC2 : ContDiffOn ℝ 2
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc (0 : ℝ) 1) :=
    intervalDomainLpDiffusionTest_contDiffOn_two_of_regularity
      hsol ht0 htT
  have hdw0 :
      derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 0 = 0 :=
    intervalDomain_solution_derivWithin_u_left_zero hsol ht0 htT
  have hdw1 :
      derivWithin (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) 1 = 0 :=
    intervalDomain_solution_derivWithin_u_right_zero hsol ht0 htT
  have htest_cont : ContinuousOn
      (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
      (Set.Icc 0 1) :=
    htestC2.continuousOn
  have hf1_cont : ContinuousOn (deriv (intervalDomainLift (u t)))
      (Set.Icc 0 1) :=
    deriv_intervalDomainLift_continuousOn_Icc_of_regularity hCu hdw0 hdw1
  have htest_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt
        (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t))
        (deriv
          (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) x)
        (Set.Ioi x) x := fun x hx =>
    (hasDerivAt_of_contDiffOn_two_interior htestC2 hx).hasDerivWithinAt
  have hf_deriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (deriv (intervalDomainLift (u t)))
        (deriv (deriv (intervalDomainLift (u t))) x) (Set.Ioi x) x :=
    fun x hx =>
      (hasDerivAt_deriv_of_contDiffOn_two_interior hCu hx).hasDerivWithinAt
  have htest1_int : IntervalIntegrable
      (deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)))
      volume 0 1 :=
    intervalIntegrable_deriv_of_contDiffOn_two htestC2
  have hf2_int : IntervalIntegrable
      (deriv (deriv (intervalDomainLift (u t)))) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hCu
  have hbdryR :
      deriv (intervalDomainLift (u t)) 1 =
        intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_one (u t),
      (hsol.neumann ht0 htT intervalDomain_rightEndpoint_mem_boundary).1]
  have hbdryL :
      deriv (intervalDomainLift (u t)) 0 =
        intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint := by
    rw [deriv_intervalDomainLift_eq_zero_at_zero (u t),
      (hsol.neumann ht0 htT intervalDomain_leftEndpoint_mem_boundary).1]
  exact intervalDomain_spatial_integrationByParts_identity
    (intervalDomainLpDiffusionTest pExp u t) (u t)
    htest_cont hf1_cont htest_deriv hf_deriv2
    htest1_int hf2_int hbdryR hbdryL
theorem intervalDomain_lp_diffusion_test_deriv_eq
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
      (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) *
        deriv (intervalDomainLift (u t)) y := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := (hsol.regularity.2.2.2.2.1 t ht).1
  by_cases hy0 : y = 0
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_zero (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.1]
    ring
  by_cases hy1 : y = 1
  · subst y
    rw [deriv_intervalDomainLift_eq_zero_at_one (intervalDomainLpDiffusionTest pExp u t),
        hclosed.2.2]
    ring
  have hyIoo : y ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne hy.1 (fun h => hy0 h.symm),
      lt_of_le_of_ne hy.2 hy1⟩
  have hu_has :
      HasDerivAt (intervalDomainLift (u t))
        (deriv (intervalDomainLift (u t)) y) y :=
    hasDerivAt_of_contDiffOn_two_interior hclosed.1 hyIoo
  have hu_pos : 0 < intervalDomainLift (u t) y := by
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hyIoo
    have hpos : 0 < u t (⟨y, hyIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simpa [intervalDomainLift, hyIcc] using hpos
  have hpow0 :=
    hu_has.rpow_const (p := pExp - 1) (Or.inl (ne_of_gt hu_pos))
  have hpow :
      HasDerivAt (fun z => (intervalDomainLift (u t) z) ^ (pExp - 1))
        (deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2)) y := by
    refine hpow0.congr_deriv ?_
    ring_nf
  have htest_eq :
      intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)
        =ᶠ[𝓝 y]
      fun z => (intervalDomainLift (u t) z) ^ (pExp - 1) := by
    filter_upwards [Ioo_mem_nhds hyIoo.1 hyIoo.2] with z hz
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
    have hpos : 0 < u t (⟨z, hzIcc⟩ : intervalDomain.Point) :=
      hsol.u_pos_prime ht0 htT
    simp only [intervalDomainLift, intervalDomainLpDiffusionTest, dif_pos hzIcc,
      abs_of_pos hpos]
    calc
      u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) =
        u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 2) *
          u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^
            ((pExp - 2) + 1) := by
          rw [Real.rpow_add hpos]
      _ = u t (⟨z, hzIcc⟩ : intervalDomain.Point) ^ (pExp - 1) := by
          congr 1
          ring
  have htest_has := hpow.congr_of_eventuallyEq htest_eq
  have hderiv_test :
      deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y =
        deriv (intervalDomainLift (u t)) y *
          (pExp - 1) * (intervalDomainLift (u t) y) ^ (pExp - 2) :=
    htest_has.deriv
  rw [hderiv_test]
  ring
theorem intervalDomain_lp_diffusion_test_deriv_mul_deriv_eq
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (intervalDomainLpDiffusionTest pExp u t)) y *
        deriv (intervalDomainLift (u t)) y =
      (pExp - 1) *
        ((intervalDomainLift (u t) y) ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) y| ^ 2) := by
  rw [intervalDomain_lp_diffusion_test_deriv_eq
    (pExp := pExp) hsol ht0 htT hy]
  ring_nf
  rw [sq_abs]
theorem intervalDomain_lp_diffusion_dissipation_eq_weighted_gradient
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpDiffusionDissipation pExp u t =
      (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpDiffusionDissipation
  unfold intervalDomainDerivativePairIntegral
  unfold intervalDomainLpWeightedGradientDissipation
  change (∫ y in (0 : ℝ)..1, _) =
    (pExp - 1) * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  have hpoint :=
    intervalDomain_lp_diffusion_test_deriv_mul_deriv_eq
      (pExp := pExp) hsol ht0 htT hy
  simpa [intervalDomainLift, hy, intervalDomain, intervalDomainGradNorm,
    sq_abs, mul_assoc]
    using hpoint
theorem intervalDomain_lp_energy_hCrossControl_of_regularity
    {params : CM2Params} {T pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hpExp : 1 < pExp)
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ∀ t, 0 < t → t < T →
      -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t ≤
        (|params.χ₀| * (pExp - 1)) *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) := by
  intro t ht0 htT
  exact intervalDomain_lp_crossControl_of_regularity hpExp hsol ht0 htT
theorem intervalDomain_lp_energy_hDiffusionCoercive_of_regularity
    {params : CM2Params} {T pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v) :
    ∀ t, 0 < t → t < T →
      (pExp - 1) * intervalDomainLpWeightedGradientDissipation pExp u t ≤
        intervalDomainLpDiffusionDissipation pExp u t := by
  intro t ht0 htT
  rw [intervalDomain_lp_diffusion_dissipation_eq_weighted_gradient
    (pExp := pExp) hsol ht0 htT]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
/-- Powers of positive classical solution slices are interval-integrable on
the concrete unit interval. -/
theorem intervalDomain_u_rpow_intervalIntegrable_of_regularity
    {params : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable
      (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ q))
      MeasureTheory.volume 0 1 := by
  have hCu : ContDiffOn ℝ 2
      (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ⟨ht0, htT⟩).1.1
  have hne :
      ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≠ 0 := by
    intro y hy
    exact ne_of_gt (intervalDomain_solution_lift_u_pos hsol ht0 htT hy)
  have hcont_power : ContinuousOn
      (fun y => (intervalDomainLift (u t) y) ^ q)
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hCu.continuousOn.rpow_const
      (fun y hy => Or.inl (hne y hy))
  have hcont_lift : ContinuousOn
      (intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ q))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one] at hcont_power ⊢
    refine hcont_power.congr ?_
    intro y hy
    simp [intervalDomainLift, hy]
  exact hcont_lift.intervalIntegrable
/-- The lower-order comparison frontier follows from positivity, finite unit
volume, and the bootstrap hypothesis `rho > 0`.  The constants are
`Klow = params.a + 1` and `Llow = params.a + 1`. -/
theorem intervalDomainLpLowerOrderControl_of_regularity
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot :
      AbstractLpBootstrapHypothesis intervalDomain u (params.N : ℝ) T rho p0) :
    IntervalDomainLpLowerOrderControl params u T rho p0 := by
  intro pExp hp
  refine ⟨params.a + 1, by linarith [params.ha], params.a + 1, ?_⟩
  intro t ht0 htT
  have hrho_nonneg : 0 ≤ rho :=
    (AbstractLpBootstrapHypothesis.rho_pos hboot).le
  have hpExp_pos : 0 < pExp := by
    have hp0_gt_one : 1 < p0 := by
      have hthreshold := AbstractLpBootstrapHypothesis.p0_gt_threshold hboot
      have hone_le :
          (1 : ℝ) ≤ max 1 (rho * (params.N : ℝ) / 2) :=
        le_max_left _ _
      linarith
    linarith
  have hpExp_nonneg : 0 ≤ pExp := hpExp_pos.le
  have hpq : pExp ≤ pExp + rho := by linarith
  have hp_int :
      IntervalIntegrable
        (intervalDomainLift
          (fun x : intervalDomain.Point => (u t x) ^ pExp))
        MeasureTheory.volume 0 1 :=
    intervalDomain_u_rpow_intervalIntegrable_of_regularity
      (q := pExp) hsol ht0 htT
  have hq_int :
      IntervalIntegrable
        (intervalDomainLift
          (fun x : intervalDomain.Point => (u t x) ^ (pExp + rho)))
        MeasureTheory.volume 0 1 :=
    intervalDomain_u_rpow_intervalIntegrable_of_regularity
      (q := pExp + rho) hsol ht0 htT
  have hpoint :
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift
            (fun x : intervalDomain.Point => (u t x) ^ pExp) y ≤
          intervalDomainLift
              (fun x : intervalDomain.Point => (u t x) ^ (pExp + rho)) y +
            1 := by
    intro y hy
    have hu_nonneg : 0 ≤ u t (⟨y, hy⟩ : intervalDomain.Point) :=
      (hsol.u_pos_prime ht0 htT).le
    simp only [intervalDomainLift, dif_pos hy]
    exact
      IntervalDomainLpMonotonicity.rpow_le_one_add_rpow_of_nonneg_of_le
        hu_nonneg hpExp_nonneg hpq
  have hintegral :
      intervalDomain.integral
          (fun x : intervalDomain.Point => (u t x) ^ pExp) ≤
        intervalDomain.integral
            (fun x : intervalDomain.Point => (u t x) ^ (pExp + rho)) +
          1 := by
    change intervalDomainIntegral _ ≤ intervalDomainIntegral _ + 1
    unfold intervalDomainIntegral
    have hle :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hp_int (hq_int.add intervalIntegrable_const) hpoint
    have hadd :
        (∫ y in (0 : ℝ)..1,
            intervalDomainLift
                (fun x : intervalDomain.Point =>
                  (u t x) ^ (pExp + rho)) y +
              1) =
          (∫ y in (0 : ℝ)..1,
            intervalDomainLift
                (fun x : intervalDomain.Point =>
                  (u t x) ^ (pExp + rho)) y) +
            1 := by
      rw [intervalIntegral.integral_add hq_int intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num [smul_eq_mul]
    simpa [hadd] using hle
  have henergy_eq :
      intervalDomainLpEnergy pExp u t =
        intervalDomain.integral
          (fun x : intervalDomain.Point => (u t x) ^ pExp) :=
    by
      unfold intervalDomainLpEnergy
      change intervalDomainIntegral _ = intervalDomainIntegral _
      unfold intervalDomainIntegral
      refine intervalIntegral.integral_congr (fun y hy => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hy
      have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
        hsol.u_pos_prime ht0 htT
      simp [intervalDomainLift, hy, abs_of_pos hu_pos]
  have hscale_nonneg : 0 ≤ params.a + 1 := by linarith [params.ha]
  rw [henergy_eq]
  have hscaled :=
    mul_le_mul_of_nonneg_left hintegral hscale_nonneg
  linarith
/-- On positive solution slices, the diffusion test with exponent `p/2 + 1`
is exactly the Moser power `u^(p/2)`. -/
theorem intervalDomainLpDiffusionTest_moser_power_lift_eq_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLift
        (fun x : intervalDomain.Point => (u t x) ^ (pExp / 2)) =
      intervalDomainLift
        (intervalDomainLpDiffusionTest (pExp / 2 + 1) u t) := by
  funext y
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · let x : intervalDomain.Point := ⟨y, hy⟩
    have hu_pos : 0 < u t x := hsol.u_pos_prime ht0 htT
    have hpow :
        (u t x) ^ (pExp / 2 + 1 - 2) * u t x =
          (u t x) ^ (pExp / 2) := by
      calc
        (u t x) ^ (pExp / 2 + 1 - 2) * u t x =
            (u t x) ^ (pExp / 2 + 1 - 2) * (u t x) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
        _ = (u t x) ^ ((pExp / 2 + 1 - 2) + 1) := by
              rw [Real.rpow_add hu_pos]
        _ = (u t x) ^ (pExp / 2) := by
              congr 1
              ring
    simp [intervalDomainLift, intervalDomainLpDiffusionTest, hy, x,
      abs_of_pos hu_pos, hpow]
  · simp [intervalDomainLift, hy]
/-- Pointwise chain rule for the Moser power on the interval lift. -/
theorem intervalDomain_moser_power_deriv_eq_of_regularity
    {params : CM2Params} {T t pExp y : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    deriv
        (intervalDomainLift
          (fun x : intervalDomain.Point => (u t x) ^ (pExp / 2))) y =
      (pExp / 2) * (intervalDomainLift (u t) y) ^ (pExp / 2 - 1) *
        deriv (intervalDomainLift (u t)) y := by
  have hfun :=
    intervalDomainLpDiffusionTest_moser_power_lift_eq_of_regularity
      (pExp := pExp) hsol ht0 htT
  rw [hfun]
  have htest :=
    intervalDomain_lp_diffusion_test_deriv_eq
      (pExp := pExp / 2 + 1) hsol ht0 htT hy
  rw [show pExp / 2 + 1 - 1 = pExp / 2 by ring,
    show pExp / 2 + 1 - 2 = pExp / 2 - 1 by ring] at htest
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using htest
/-- Pointwise algebraic identity behind the Moser-gradient conversion. -/
theorem intervalDomain_moser_gradNorm_sq_eq_weighted_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T)
    (x : intervalDomain.Point) :
    (intervalDomain.gradNorm
        (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2)) x) ^ 2 =
      (pExp / 2) ^ 2 *
        ((u t x) ^ (pExp - 2) *
          (intervalDomain.gradNorm (u t) x) ^ 2) := by
  let y : ℝ := x.1
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := x.2
  have hu_pos : 0 < u t x := hsol.u_pos_prime ht0 htT
  have hderiv :=
    intervalDomain_moser_power_deriv_eq_of_regularity
      (pExp := pExp) hsol ht0 htT hy
  have hpow : ((u t x) ^ (pExp / 2 - 1)) ^ 2 =
      (u t x) ^ (pExp - 2) := by
    calc
      ((u t x) ^ (pExp / 2 - 1)) ^ 2 =
          (u t x) ^ (pExp / 2 - 1) *
            (u t x) ^ (pExp / 2 - 1) := by
            ring
      _ = (u t x) ^ ((pExp / 2 - 1) + (pExp / 2 - 1)) := by
            rw [Real.rpow_add hu_pos]
      _ = (u t x) ^ (pExp - 2) := by
            congr 1
            ring
  change
    |deriv
      (intervalDomainLift
        (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2))) x.1| ^ 2 =
      (pExp / 2) ^ 2 *
        ((u t x) ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x.1| ^ 2)
  rw [hderiv]
  have hlift : intervalDomainLift (u t) y = u t x :=
    intervalDomainLift_coe_apply (u t) x
  rw [hlift]
  calc
    |pExp / 2 * (u t x) ^ (pExp / 2 - 1) *
        deriv (intervalDomainLift (u t)) x.1| ^ 2 =
        (pExp / 2) ^ 2 *
          (((u t x) ^ (pExp / 2 - 1)) ^ 2 *
            |deriv (intervalDomainLift (u t)) x.1| ^ 2) := by
          rw [sq_abs, sq_abs (deriv (intervalDomainLift (u t)) x.1)]
          ring
    _ =
        (pExp / 2) ^ 2 *
          ((u t x) ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x.1| ^ 2) := by
          rw [hpow]
/-- Integrated Moser-gradient identity on positive classical solution slices. -/
theorem intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomain.integral
        (fun x =>
          (intervalDomain.gradNorm
            (fun y : intervalDomain.Point => (u t y) ^ (pExp / 2)) x) ^ 2) =
      (pExp / 2) ^ 2 *
        intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpWeightedGradientDissipation
  change intervalDomainIntegral _ = (pExp / 2) ^ 2 * intervalDomainIntegral _
  unfold intervalDomainIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  let x : intervalDomain.Point := ⟨y, hy⟩
  have hpoint :=
    intervalDomain_moser_gradNorm_sq_eq_weighted_of_regularity
      (pExp := pExp) hsol ht0 htT x
  simpa [intervalDomainLift, hy, x] using hpoint
/-- The Moser-gradient conversion frontier follows from the real-power chain
rule on positive classical solution slices.  Since the committed weighted
dissipation is the plain integral, `cGrad = (pExp / 2)^2`. -/
theorem intervalDomainLpMoserGradientControl_of_regularity
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot :
      AbstractLpBootstrapHypothesis intervalDomain u (params.N : ℝ) T rho p0) :
    IntervalDomainLpMoserGradientControl u T p0 := by
  intro pExp hp
  have hp0_gt_one : 1 < p0 := by
    have hthreshold := AbstractLpBootstrapHypothesis.p0_gt_threshold hboot
    have hone_le :
        (1 : ℝ) ≤ max 1 (rho * (params.N : ℝ) / 2) :=
      le_max_left _ _
    linarith
  have hpExp_pos : 0 < pExp := by linarith
  refine ⟨(pExp / 2) ^ 2, ?_, ?_⟩
  · exact sq_pos_of_pos (by linarith)
  · intro t ht0 htT
    rw [intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
      (params := params) (T := T) (pExp := pExp)
      (u := u) (v := v) hsol ht0 htT]
/-- Positivity of the classical solution makes every interval-domain power
integral nonnegative. -/
theorem intervalDomain_integral_u_rpow_nonneg_of_regularity
    {params : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ intervalDomain.integral (fun x => (u t x) ^ q) := by
  change 0 ≤ intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simpa [intervalDomainLift, hy] using Real.rpow_nonneg hu_pos.le q
/-- On positive classical solution slices, the repository's absolute Lp energy
is the same as the plain `u^p` energy used in the statement layer. -/
theorem intervalDomainLpEnergy_eq_power_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    intervalDomainLpEnergy pExp u t =
      intervalDomain.integral (fun x => (u t x) ^ pExp) := by
  unfold intervalDomainLpEnergy
  change intervalDomainIntegral _ = intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le zero_le_one] at hy
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simp [intervalDomainLift, hy, abs_of_pos hu_pos]
/-- Local-in-time version of `intervalDomainLpEnergy_eq_power_of_regularity`,
used to transport the derivative from `|u|^p` to `u^p`. -/
theorem intervalDomainLpEnergy_eventuallyEq_power_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (fun τ => intervalDomainLpEnergy pExp u τ) =ᶠ[nhds t]
      fun τ => intervalDomain.integral (fun x => (u τ x) ^ pExp) := by
  filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
  exact intervalDomainLpEnergy_eq_power_of_regularity
    (pExp := pExp) hsol hs.1 hs.2
end Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
end
end

open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality

theorem solution
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hcross : CrossDiffusionBootstrapEstimate intervalDomain params T rho u v)
    (hboot :
      AbstractLpBootstrapHypothesis intervalDomain u (params.N : ℝ) T rho p0) :
    LpBootstrapEnergyInequality intervalDomain u T rho p0 := by
  intro pExp hp
  have hgrad : IntervalDomainLpMoserGradientControl u T p0 :=
    intervalDomainLpMoserGradientControl_of_regularity hsol hboot
  have hlower : IntervalDomainLpLowerOrderControl params u T rho p0 :=
    intervalDomainLpLowerOrderControl_of_regularity hsol hboot
  have hp0_gt_one : 1 < p0 := by
    have hthreshold := AbstractLpBootstrapHypothesis.p0_gt_threshold hboot
    have hone_le :
        (1 : ℝ) ≤ max 1 (rho * (params.N : ℝ) / 2) :=
      le_max_left _ _
    linarith
  have hpExp : 1 < pExp := by linarith
  let A0 : ℝ := pExp - 1
  let chiBound : ℝ := |params.χ₀| * (pExp - 1)
  let eps : ℝ := A0 / (2 * (chiBound + 1))
  have hA0_pos : 0 < A0 := by
    dsimp [A0]
    linarith
  have hpExp_ne : pExp ≠ 0 := by linarith
  have hchiBound_nonneg : 0 ≤ chiBound := by
    dsimp [chiBound]
    exact mul_nonneg (abs_nonneg _) (by linarith)
  have hden_pos : 0 < 2 * (chiBound + 1) := by
    nlinarith
  have heps_pos : 0 < eps := by
    dsimp [eps]
    exact div_pos hA0_pos hden_pos
  obtain ⟨Ccross, hCrossAt⟩ := hcross eps heps_pos pExp hpExp
  obtain ⟨cGrad, hcGrad_pos, hGradAt⟩ := hgrad pExp hp
  obtain ⟨Klow, hKlow_pos, Llow, hLowerAt⟩ := hlower pExp hp
  have habsorb_half :
      chiBound * eps ≤ A0 / 2 := by
    simpa [eps] using
      intervalDomain_young_absorption_coefficient_half
        (A := A0) (chiBound := chiBound) hA0_pos hchiBound_nonneg
  have hAabs_pos : 0 < A0 - chiBound * eps := by
    nlinarith
  let Acoef : ℝ := (A0 - chiBound * eps) / cGrad
  let K : ℝ := max 1 (chiBound * Ccross + Klow)
  have hAcoef_pos : 0 < Acoef := by
    dsimp [Acoef]
    exact div_pos hAabs_pos hcGrad_pos
  have hK_pos : 0 < K := by
    dsimp [K]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Acoef, hAcoef_pos, 1, by norm_num, K, hK_pos, Llow, ?_⟩
  intro t ht0 htT
  set Y : ℝ :=
    (1 / pExp) *
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t
  set G : ℝ := intervalDomainLpWeightedGradientDissipation pExp u t
  set H : ℝ :=
    intervalDomain.integral (fun x =>
      (intervalDomain.gradNorm (fun y => (u t y) ^ (pExp / 2)) x) ^ 2)
  set E : ℝ := intervalDomainLpEnergy pExp u t
  set Z : ℝ :=
    intervalDomain.integral (fun x => (u t x) ^ (pExp + rho))
  set R : ℝ := intervalDomainLpLogisticIntegral params pExp u t
  have hLpTime :
      ∀ s, 0 < s → s < T →
        deriv (fun τ => intervalDomainLpEnergy pExp u τ) s =
          pExp *
            intervalDomain.integral
              (intervalDomainLpEnergyWeightedTimeTerm pExp u s) :=
    intervalDomain_lp_energy_hLpTime_criterion (q := pExp) hsol
  have hPDEIntegral :=
    intervalDomain_lp_energy_hPDEIntegral_of_regularity
      (pExp := pExp) hsol ht0 htT
  have hIBP :=
    intervalDomain_lp_energy_hIBP_of_regularity
      (pExp := pExp) hsol ht0 htT
  have hNeuR :
      intervalDomain.normalDeriv (u t) intervalDomainRightEndpoint = 0 :=
    (hsol.neumann ht0 htT intervalDomain_rightEndpoint_mem_boundary).1
  have hNeuL :
      intervalDomain.normalDeriv (u t) intervalDomainLeftEndpoint = 0 :=
    (hsol.neumann ht0 htT intervalDomain_leftEndpoint_mem_boundary).1
  have hDiffusionCoercive :
      A0 * intervalDomainLpWeightedGradientDissipation pExp u t ≤
        intervalDomainLpDiffusionDissipation pExp u t := by
    simpa [A0] using
      intervalDomain_lp_energy_hDiffusionCoercive_of_regularity
        (params := params) (T := T) (pExp := pExp)
        (u := u) (v := v) hsol t ht0 htT
  have hCrossControl :
      -params.χ₀ * intervalDomainLpChemotaxisIntegral params pExp u v t ≤
        chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) := by
    simpa [chiBound] using
      intervalDomain_lp_energy_hCrossControl_of_regularity
        (params := params) (T := T) (pExp := pExp)
        (u := u) (v := v) hpExp hsol t ht0 htT
  have hbasic :
      Y + A0 * G ≤
        chiBound *
            intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) +
          R := by
    simpa [Y, G, R, intervalDomainLpEnergy] using
      intervalDomain_lp_energy_gradient_inequality_of_criteria
        (params := params) (T := T) (pExp := pExp)
        (A := A0) (chiBound := chiBound) (t := t)
        (u := u) (v := v) hpExp_ne ht0 htT hLpTime
        hPDEIntegral hIBP hNeuR hNeuL hDiffusionCoercive hCrossControl
  have hCrossAt_t :
      intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) ≤
        eps * G + Ccross * Z := by
    simpa [G, Z, intervalDomainLpWeightedGradientDissipation] using
      hCrossAt t ht0 htT
  have hscaled :
      chiBound *
          intervalDomain.crossDiffusionEnergyTerm params pExp (u t) (v t) ≤
        chiBound * (eps * G + Ccross * Z) :=
    mul_le_mul_of_nonneg_left hCrossAt_t hchiBound_nonneg
  have hpre :
      Y + A0 * G ≤ chiBound * (eps * G + Ccross * Z) + R := by
    linarith
  have habsorbed :
      Y + (A0 - chiBound * eps) * G ≤ chiBound * Ccross * Z + R := by
    calc
      Y + (A0 - chiBound * eps) * G
          = Y + A0 * G - chiBound * (eps * G) := by ring
      _ ≤ chiBound * (eps * G + Ccross * Z) + R -
            chiBound * (eps * G) := by
          linarith
      _ = chiBound * Ccross * Z + R := by ring
  have hLogistic :
      R ≤ params.a * E := by
    simpa [R, E] using
      intervalDomain_lp_logisticIntegral_le_a_energy_of_regularity
        hsol ht0 htT
  have hLower_t :
      (params.a + 1) * E ≤ Klow * Z + Llow := by
    simpa [E, Z] using hLowerAt t ht0 htT
  have hclosed :
      Y + (A0 - chiBound * eps) * G + E ≤
        (chiBound * Ccross + Klow) * Z + Llow := by
    linarith
  have hGrad_t : H ≤ cGrad * G := by
    simpa [H, G] using hGradAt t ht0 htT
  have hAgrad :
      Acoef * H ≤ (A0 - chiBound * eps) * G := by
    calc
      Acoef * H ≤ Acoef * (cGrad * G) :=
        mul_le_mul_of_nonneg_left hGrad_t hAcoef_pos.le
      _ = (A0 - chiBound * eps) * G := by
        dsimp [Acoef]
        field_simp [ne_of_gt hcGrad_pos]
  have hwith_moser :
      Y + Acoef * H + E ≤
        (chiBound * Ccross + Klow) * Z + Llow := by
    linarith
  have hZ_nonneg : 0 ≤ Z := by
    simpa [Z] using
      intervalDomain_integral_u_rpow_nonneg_of_regularity
        (params := params) (T := T) (t := t) (q := pExp + rho)
        (u := u) (v := v) hsol ht0 htT
  have hcoeff_le_K : chiBound * Ccross + Klow ≤ K := by
    dsimp [K]
    exact le_max_right _ _
  have hKbound :
      (chiBound * Ccross + Klow) * Z + Llow ≤ K * Z + Llow := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff_le_K hZ_nonneg
    linarith
  have hfinal : Y + Acoef * H + E ≤ K * Z + Llow := by
    exact hwith_moser.trans hKbound
  have hEnergyEq :=
    intervalDomainLpEnergy_eq_power_of_regularity
      (pExp := pExp) hsol ht0 htT
  have hDerivEq :
      deriv (fun τ => intervalDomainLpEnergy pExp u τ) t =
        deriv
          (fun τ => intervalDomain.integral (fun x => (u τ x) ^ pExp)) t :=
    (intervalDomainLpEnergy_eventuallyEq_power_of_regularity
      (pExp := pExp) hsol ht0 htT).deriv_eq
  rw [← hDerivEq, ← hEnergyEq]
  simpa [Y, H, E, Z] using hfinal
