-- Prove2me | Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
-- name    : Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:05.915207+00:00
-- url     : https://prove2.me/theorems/14c790ab-8304-546b-99bd-62dafe6bc4b0
-- title:
--   Continuous representative of the general-mobility chemotactic divergence
-- statement:
--   The definitions introduce a real-line version of the interval divergence that is zero outside $[0,1]$ and a separate product-rule expression for the spatial derivative of the flux $u^m v_x(1+v)^{-\beta}$. In the latter expression the elliptic equation supplies the term $\mu v-\nu u^\gamma$ in place of $v_{xx}$.
--   $$
--   m u^{m-1}u_xv_x(1+v)^{-\beta}+u^m(\mu v-\nu u^\gamma)(1+v)^{-\beta}-\beta u^m v_x^2(1+v)^{-\beta-1}.
--   $$
--   The real-line representative of an interval function agrees with that function on $(0,1)$. For a classical solution with horizon $T$, at every $0<t<T$ the chemotactic divergence agrees with the displayed expression on $(0,1)$, and the expression is continuous on $[0,1]$.
--
--   The continuous expression determines the one-sided limits of the interior divergence at the endpoints without identifying those limits with independently assigned endpoint values of the divergence.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMChemDivBoundaryLimit.lean, lines 20-211, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_2a.hex_b0.Def_Chemotaxis_Paper2_IntervalDomainFluxIntegrandDeriv
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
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

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMMinPersistence
/-- Real-line representative of the faithful general-`m` divergence, used
only under one-sided interior filters. -/
def boundaryChemDivMReal
    (p : CM2Params) (u v : intervalDomainPoint → ℝ) (y : ℝ) : ℝ :=
  if hy : y ∈ Set.Icc (0 : ℝ) 1 then
    intervalDomainChemotaxisDivM p u v ⟨y, hy⟩
  else 0
/-- Closed-interval physical product-rule representative of `Q_x` for
`Q = u^m v_x (1+v)^(-beta)`. -/
def classicalChemDivMPhysicalRep (p : CM2Params)
    (u v : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  let U := intervalDomainLift (u t)
  let V := intervalDomainLift (v t)
  (p.m * U x ^ (p.m - 1) * deriv U x) * deriv V x *
      (1 + V x) ^ (-p.β) +
    U x ^ p.m * (p.μ * V x - p.ν * U x ^ p.γ) *
      (1 + V x) ^ (-p.β) -
    p.β * U x ^ p.m * deriv V x ^ 2 *
      (1 + V x) ^ (-p.β - 1)
 theorem lift_eq_interior_from_e05edcd1ba (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
/-- On the open interval the literal faithful divergence equals the physical
closed-interval representative. -/
theorem intervalDomainMChemotaxisDiv_eq_physicalRep_interior
    {p : CM2Params} {T t x : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDivM p (u t) (v t)
        ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
      classicalChemDivMPhysicalRep p u v t x := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 : ContDiffOn ℝ 2 U (Set.Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).1
  have hV2 : ContDiffOn ℝ 2 V (Set.Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have hU := (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
    isOpen_Ioo hU2 hx).1
  have hVpair := Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
    isOpen_Ioo hV2 hx
  have hUpos : 0 < U x := by
    dsimp [U]
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hx]
    exact hsol.u_pos_prime ht0 htT
  have hVnn : 0 ≤ V x := by
    dsimp [V]
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (v t) hx]
    exact hsol.v_nonneg ht0 htT
  have hbase : 0 < 1 + V x := by linarith
  have hUpow := hU.rpow_const (p := p.m) (Or.inl hUpos.ne')
  have hPeq : (fun y => deriv V y / (1 + V y) ^ p.β) =
      (fun y => deriv V y * (1 + V y) ^ (-p.β)) := by
    funext y
    have hypos : 0 < 1 + V y := by
      have hvnn : 0 ≤ V y := by
        dsimp [V]
        unfold intervalDomainLift
        split_ifs
        · exact hsol.v_nonneg ht0 htT
        · exact le_rfl
      linarith
    rw [Real.rpow_neg hypos.le, div_eq_mul_inv]
  have hP : HasDerivAt
      (fun y => deriv V y / (1 + V y) ^ p.β)
      (-p.β * (1 + V x) ^ (-p.β - 1) * deriv V x ^ 2 +
        (1 + V x) ^ (-p.β) * deriv (deriv V) x) x := by
    rw [hPeq]
    exact Chemotaxis.MinPersistenceAtoms.flux_integrand_hasDerivAt
      hVpair.1 hVpair.2 hbase
  have hmul : HasDerivAt
      (fun y => U y ^ p.m * (deriv V y / (1 + V y) ^ p.β))
      ((deriv U x * p.m * U x ^ (p.m - 1)) *
          (deriv V x / (1 + V x) ^ p.β) +
        U x ^ p.m *
          (-p.β * (1 + V x) ^ (-p.β - 1) * deriv V x ^ 2 +
            (1 + V x) ^ (-p.β) * deriv (deriv V) x)) x := by
    have hsimpa := hUpow.mul hP
    exact hsimpa
  have hpv := hsol.pde_v ht0 htT
    (show (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) ∈
      intervalDomainM.inside from hx)
  have hvxx : deriv (deriv V) x = p.μ * V x - p.ν * U x ^ p.γ := by
    dsimp [U, V]
    rw [_root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (v t) hx, _root_.Chemotaxis.Paper2.IntervalDomainMMinPersistence.lift_eq_interior_from_e05edcd1ba (u t) hx]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint) =
          deriv (deriv (intervalDomainLift (v t))) x := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hden : deriv V x / (1 + V x) ^ p.β =
      deriv V x * (1 + V x) ^ (-p.β) := by
    rw [Real.rpow_neg hbase.le, div_eq_mul_inv]
  unfold intervalDomainChemotaxisDivM
  have hfun :
      (fun y => intervalDomainLift (u t) y ^ p.m *
          deriv (intervalDomainLift (v t)) y /
            (1 + intervalDomainLift (v t) y) ^ p.β) =
        (fun y => U y ^ p.m *
          (deriv V y / (1 + V y) ^ p.β)) := by
    funext y
    dsimp [U, V]
    rw [mul_div_assoc]
  rw [hfun, hmul.deriv, hvxx, hden]
  simp only [classicalChemDivMPhysicalRep]
  dsimp [U, V]
  ring
/-- The physical representative is continuous on the closed spatial
interval at every positive classical time. -/
theorem classicalChemDivMPhysicalRep_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (classicalChemDivMPhysicalRep p u v t)
      (Set.Icc (0 : ℝ) 1) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hclosed := hsol.regularity.2.2.2.2.1 t ht
  have hU2 : ContDiffOn ℝ 2 U (Set.Icc (0 : ℝ) 1) := hclosed.1.1
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := hclosed.2.1
  have hU : ContinuousOn U (Set.Icc (0 : ℝ) 1) := hU2.continuousOn
  have hV : ContinuousOn V (Set.Icc (0 : ℝ) 1) := hV2.continuousOn
  have hdU : ContDiffOn ℝ 1 (deriv U) (Set.Icc (0 : ℝ) 1) := by
    exact Chemotaxis.Paper2.IntervalDomainM.deriv_lift_contDiffOn_one_Icc
      hU2
      (Chemotaxis.Paper2.IntervalDomainM.derivWithin_left_zero
        hsol ht0 htT u (Or.inl rfl))
      (Chemotaxis.Paper2.IntervalDomainM.derivWithin_right_zero
        hsol ht0 htT u (Or.inl rfl))
  have hdV : ContDiffOn ℝ 1 (deriv V) (Set.Icc (0 : ℝ) 1) := by
    exact Chemotaxis.Paper2.IntervalDomainM.deriv_lift_contDiffOn_one_Icc
      hV2
      (Chemotaxis.Paper2.IntervalDomainM.derivWithin_left_zero
        hsol ht0 htT v (Or.inr rfl))
      (Chemotaxis.Paper2.IntervalDomainM.derivWithin_right_zero
        hsol ht0 htT v (Or.inr rfl))
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    dsimp [U]
    simpa [intervalDomainLift, hx] using
      hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht0 htT
  have hVnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    dsimp [V]
    simpa [intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomainPoint)) ht0 htT
  have hUm : ContinuousOn (fun x => U x ^ p.m) (Set.Icc (0 : ℝ) 1) :=
    hU.rpow_const (fun x hx => Or.inl (hUpos x hx).ne')
  have hUm1 : ContinuousOn (fun x => U x ^ (p.m - 1))
      (Set.Icc (0 : ℝ) 1) :=
    hU.rpow_const (fun x hx => Or.inl (hUpos x hx).ne')
  have hUg : ContinuousOn (fun x => U x ^ p.γ) (Set.Icc (0 : ℝ) 1) :=
    hU.rpow_const (fun _ _ => Or.inr p.hγ.le)
  have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add hV
  have hden : ContinuousOn (fun x => (1 + V x) ^ (-p.β))
      (Set.Icc (0 : ℝ) 1) :=
    hbase.rpow_const (fun x hx => Or.inl (by
      have := hVnn x hx
      linarith))
  have hden1 : ContinuousOn (fun x => (1 + V x) ^ (-p.β - 1))
      (Set.Icc (0 : ℝ) 1) :=
    hbase.rpow_const (fun x hx => Or.inl (by
      have := hVnn x hx
      linarith))
  have hphysical : ContinuousOn
      (fun x => p.μ * V x - p.ν * U x ^ p.γ) (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hV).sub (continuousOn_const.mul hUg)
  have hterm1 : ContinuousOn
      (fun x => (p.m * U x ^ (p.m - 1) * deriv U x) * deriv V x *
        (1 + V x) ^ (-p.β)) (Set.Icc (0 : ℝ) 1) :=
    (((continuousOn_const.mul hUm1).mul hdU.continuousOn).mul
      hdV.continuousOn).mul hden
  have hterm2 : ContinuousOn
      (fun x => U x ^ p.m * (p.μ * V x - p.ν * U x ^ p.γ) *
        (1 + V x) ^ (-p.β)) (Set.Icc (0 : ℝ) 1) :=
    (hUm.mul hphysical).mul hden
  have hterm3 : ContinuousOn
      (fun x => p.β * U x ^ p.m * deriv V x ^ 2 *
        (1 + V x) ^ (-p.β - 1)) (Set.Icc (0 : ℝ) 1) :=
    (((continuousOn_const.mul hUm).mul (hdV.continuousOn.pow 2)).mul hden1)
  have hsimpa := (hterm1.add hterm2).sub hterm3
  simp only [U, V] at hsimpa ⊢; exact hsimpa
end Chemotaxis.Paper2.IntervalDomainMMinPersistence
end
end


