-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_rectangle_boundary_left_balance
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:17.273163+00:00
-- url     : https://prove2.me/submissions/f313300c-96f8-4551-b039-4afd8b5002c8

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Boundary (left) second-derivative test.**  A right-boundary minimum with
vanishing Neumann right-limit forces a nonnegative `w''` right-limit. -/
theorem boundary_min_deriv2_rlimit_nonneg
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmin : ∀ x ∈ Set.Ioo (0 : ℝ) η, w 0 ≤ w x)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    0 ≤ V := by
  by_contra hV
  push Not at hV
  -- A right-neighbourhood `(0,δ)` where `w'' < V/2 < 0`.
  have hVhalf : V / 2 < 0 := by linarith
  have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), deriv (deriv w) x < V / 2 :=
    hw''lim.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ_mem, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hev (Ioo_mem_nhdsGT hη))
  have hδ_pos : 0 < δ := hδ_mem
  have hw''neg : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv (deriv w) x < 0 := fun x hx =>
    lt_trans (hδ_sub hx).1 hVhalf
  have hsubη : Set.Ioo (0:ℝ) δ ⊆ Set.Ioo (0:ℝ) η := fun x hx => (hδ_sub hx).2
  -- `w'` is antitone on `(0,δ)` (`w'' ≤ 0`).
  have hw'_anti : AntitoneOn (deriv w) (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd2 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd2 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hd2 x (hsubη hx)).deriv]
      exact (hw''neg x hx).le
  -- Hence `w' ≤ 0` on `(0,δ)` (antitone with right-limit `0`).
  have hw'_nonpos : ∀ x ∈ Set.Ioo (0:ℝ) δ, deriv w x ≤ 0 := by
    intro x hx
    refine ge_of_tendsto hw'lim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw'_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  -- Hence `w` is antitone on `(0,δ)`.
  have hw_anti : AntitoneOn w (Set.Ioo (0:ℝ) δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun x hx => ((hd1 x (hsubη hx)).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hd1 x (hsubη hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact hw'_nonpos x hx
  -- `w(x) ≤ w(0)` (antitone with right-limit `w(0)`); with `hmin`, `w(x)=w(0)`.
  have hw_le : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x ≤ w 0 := by
    intro x hx
    have hcont0 : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds (w 0)) :=
      hwcont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    refine ge_of_tendsto hcont0 ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hw_anti ⟨hy.1, lt_trans hy.2 hx.2⟩ hx (le_of_lt hy.2)
  have hw_const : ∀ x ∈ Set.Ioo (0:ℝ) δ, w x = w 0 := fun x hx =>
    le_antisymm (hw_le x hx) (hmin x (hsubη hx))
  -- `w ≡ w 0` on the open `(0,δ)` ⇒ `w'' = 0` there ⇒ contradiction.
  set x₀ : ℝ := δ / 2 with hx₀_def
  have hx₀_mem : x₀ ∈ Set.Ioo (0:ℝ) δ := ⟨by positivity, by simp only [hx₀_def]; linarith⟩
  have hev_const : w =ᶠ[nhds x₀] (fun _ => w 0) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx₀_mem)
      (fun y hy => hw_const y hy)
  have hderiv0 : deriv w =ᶠ[nhds x₀] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_mem] with y hy
    have : w =ᶠ[nhds y] (fun _ => w 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)
        (fun z hz => hw_const z hz)
    rw [this.deriv_eq]; exact deriv_const y (w 0)
  have hd2_zero : deriv (deriv w) x₀ = 0 := by
    rw [hderiv0.deriv_eq]; exact deriv_const x₀ 0
  exact absurd hd2_zero (ne_of_lt (hw''neg x₀ hx₀_mem))
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Closure
/-- **Boundary (left) maximum 2nd-derivative test.**  Dual of
`boundary_min_deriv2_rlimit_nonneg` via `w ↦ −w`: a left-boundary maximum with
vanishing Neumann right-limit forces a nonpositive `w''` right-limit. -/
theorem boundary_max_deriv2_rlimit_nonpos
    {w : ℝ → ℝ} {η V : ℝ} (hη : 0 < η)
    (hwcont : ContinuousWithinAt w (Set.Ici 0) 0)
    (hmax : ∀ x ∈ Set.Ioo (0 : ℝ) η, w x ≤ w 0)
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt w (deriv w x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) η, HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hw'lim : Tendsto (deriv w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hw''lim : Tendsto (deriv (deriv w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds V)) :
    V ≤ 0 := by
  -- `deriv (fun y => -w y) = -deriv w` (function-level neg, matching `HasDerivAt.neg`).
  have hd1neg : deriv (fun y => -w y) = -deriv w := by
    funext y; exact deriv.neg
  have hd2neg : deriv (deriv (fun y => -w y)) = -deriv (deriv w) := by
    rw [hd1neg]; funext y; exact deriv.neg
  have key : 0 ≤ -V := by
    refine boundary_min_deriv2_rlimit_nonneg (w := fun y => -w y) (η := η) (V := -V)
      hη hwcont.neg (fun x hx => neg_le_neg (hmax x hx)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hd1neg]; exact (hd1 x hx).neg
    · intro x hx
      rw [hd1neg, ((hd2 x hx).neg).deriv]; exact (hd2 x hx).neg
    · rw [hd1neg]
      have hsimpa := hw'lim.neg
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [neg_zero] at hsimpa ⊢; exact hsimpa)
    · rw [hd2neg]
      exact hw''lim.neg
  linarith
end Chemotaxis.Paper2.Lemma31Closure
end
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Set Filter Topology
open Chemotaxis.IntervalDomain Chemotaxis.PDE
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ((∀ y ∈ Ioo (0 : ℝ) 1,
        intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 0) →
      deriv (fun r => intervalDomainLift (u r) 0) t ≤
        intervalDomainLift (u t) 0 *
            (p.a - p.b * (intervalDomainLift (u t) 0) ^ p.α) -
          p.χ₀ * (intervalDomainLift (u t) 0) ^ p.m *
            ((1 + intervalDomainLift (v t) 0) ^ (-p.β) *
              (p.μ * intervalDomainLift (v t) 0 -
                p.ν * (intervalDomainLift (u t) 0) ^ p.γ))) ∧
    ((∀ y ∈ Ioo (0 : ℝ) 1,
        intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y) →
      intervalDomainLift (u t) 0 *
            (p.a - p.b * (intervalDomainLift (u t) 0) ^ p.α) -
          p.χ₀ * (intervalDomainLift (u t) 0) ^ p.m *
            ((1 + intervalDomainLift (v t) 0) ^ (-p.β) *
              (p.μ * intervalDomainLift (v t) 0 -
                p.ν * (intervalDomainLift (u t) 0) ^ p.γ)) ≤
        deriv (fun r => intervalDomainLift (u r) 0) t) := by
  obtain ⟨hC2, _, _, hNeu, hClosed, hJDt, _⟩ := hsol.regularity
  set U : ℝ → ℝ := intervalDomainLift (u t) with hU_def
  set V : ℝ → ℝ := intervalDomainLift (v t) with hV_def
  have huC2 : ContDiffOn ℝ 2 U (Ioo (0 : ℝ) 1) := (hC2 t ht).1
  have huCont : ContinuousOn U (Icc (0 : ℝ) 1) :=
    (hClosed t ht).1.1.continuousOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hUpos : 0 < U 0 := by
    rw [hU_def, intervalDomainLift, dif_pos h0]
    exact hsol.u_pos_prime ht.1 ht.2
  have hNeuU : Tendsto (deriv U) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (hNeu t ht).1.1
  have hdu0 : deriv U 0 = 0 := (hClosed t ht).1.2.1
  have hdv0 : deriv V 0 = 0 := (hClosed t ht).2.2.1
  set G : ℝ → ℝ := fun x =>
    deriv (fun r => intervalDomainLift (u r) x) t with hG_def
  set R : ℝ → ℝ := fun x => U x * (p.a - p.b * U x ^ p.α) with hR_def
  set Cfun : ℝ → ℝ := fun x => boundaryChemDivMReal p (u t) (v t) x with hCfun_def
  set CL : ℝ := (U 0) ^ p.m * ((1 + V 0) ^ (-p.β) *
    (p.μ * V 0 - p.ν * U 0 ^ p.γ)) with hCL_def
  have hfilter : nhdsWithin (0 : ℝ) (Ioo 0 1) =
      nhdsWithin 0 (Ioi 0) := nhdsWithin_Ioo_eq_nhdsGT h01
  have hGlim : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds (G 0)) := by
    have hmaps : MapsTo (fun w => (t, w)) (Icc (0 : ℝ) 1)
        (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := fun w hw => ⟨ht, hw⟩
    have hcomp : ContinuousOn G (Icc (0 : ℝ) 1) :=
      hJDt.1.comp (Continuous.continuousOn
        (by fun_prop : Continuous fun w : ℝ => (t, w))) hmaps
    rw [← hfilter]
    exact (hcomp 0 h0).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hRlim : Tendsto R (nhdsWithin 0 (Ioi 0)) (nhds (R 0)) := by
    have hRcont : ContinuousOn R (Icc (0 : ℝ) 1) :=
      huCont.mul (continuousOn_const.sub
        (continuousOn_const.mul
          (huCont.rpow_const (fun _ _ => Or.inr p.hα.le))))
    rw [← hfilter]
    exact (hRcont 0 h0).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hUxxEq : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (deriv U) x = G x - R x + p.χ₀ * Cfun x := by
    intro x hx
    let xp : intervalDomainPoint := ⟨x, Ioo_subset_Icc_self hx⟩
    have hpde := hsol.pde_u ht.1 ht.2 (x := xp) hx
    have etd : intervalDomainM.timeDeriv u t xp = G x := by
      change deriv (fun r => u r xp) t = G x
      simp only [hG_def]
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hx)]
    have elap : intervalDomainM.laplacian (u t) xp = deriv (deriv U) x := rfl
    have echem : intervalDomainM.chemotaxisDiv p (u t) (v t) xp = Cfun x := by
      change intervalDomainChemotaxisDivM p (u t) (v t) xp =
        boundaryChemDivMReal p (u t) (v t) x
      unfold boundaryChemDivMReal
      rw [dif_pos (Ioo_subset_Icc_self hx)]
    have eu : u t xp = U x := by
      rw [hU_def, intervalDomainLift, dif_pos (Ioo_subset_Icc_self hx)]
    rw [etd, elap, echem, eu] at hpde
    rw [hR_def]
    linarith
  -- exact endpoint chemotaxis limit via the continuous physical representative
  have hphys0 : classicalChemDivMPhysicalRep p u v t 0 = CL := by
    simp only [classicalChemDivMPhysicalRep, hCL_def, ← hU_def, ← hV_def, hdu0,
      hdv0]
    ring
  have hphysCont : ContinuousOn (classicalChemDivMPhysicalRep p u v t)
      (Icc (0 : ℝ) 1) :=
    classicalChemDivMPhysicalRep_continuousOn_Icc hsol ht.1 ht.2
  have hClim : Tendsto Cfun (nhdsWithin 0 (Ioi 0)) (nhds CL) := by
    have hlim : Tendsto (classicalChemDivMPhysicalRep p u v t)
        (nhdsWithin 0 (Ioo 0 1)) (nhds CL) := by
      rw [← hphys0]
      exact (hphysCont 0 h0).mono_left
        (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have heq : Cfun =ᶠ[nhdsWithin (0 : ℝ) (Ioo (0 : ℝ) 1)]
        classicalChemDivMPhysicalRep p u v t := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hCfun_def, boundaryChemDivMReal,
        dif_pos (Ioo_subset_Icc_self hy)]
      exact intervalDomainMChemotaxisDiv_eq_physicalRep_interior
        hsol ht.1 ht.2 hy
    rw [← hfilter]
    exact (Filter.Tendsto.congr' heq.symm hlim)
  set W : ℝ := G 0 - R 0 + p.χ₀ * CL with hW_def
  have hUxxLim : Tendsto (deriv (deriv U)) (nhdsWithin 0 (Ioi 0))
      (nhds W) := by
    refine ((hGlim.sub hRlim).add (hClim.const_mul p.χ₀)).congr' ?_
    rw [← hfilter]
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hUxxEq x hx).symm
  have hUwithin : ContinuousWithinAt U (Ici 0) 0 := by
    refine (huCont 0 h0).mono_of_mem_nhdsWithin ?_
    have hIcc : Icc (0 : ℝ) 1 = Ici (0 : ℝ) ∩ Iic 1 := by
      ext z; simp [mem_Icc, mem_Ici, mem_Iic]
    rw [hIcc]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h01))
  have hd1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt U (deriv U x) x :=
    fun x hx => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo huC2 hx).1
  have hd2 : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv U) (deriv (deriv U) x) x :=
    fun x hx => (contDiffOn_two_hasDerivAt_pair isOpen_Ioo huC2 hx).2
  have hG : G 0 = W + R 0 - p.χ₀ * CL := by rw [hW_def]; ring
  constructor
  · intro hmax
    have hWle : W ≤ 0 :=
      Lemma31Closure.boundary_max_deriv2_rlimit_nonpos h01 hUwithin
        hmax hd1 hd2 hNeuU hUxxLim
    rw [show deriv (fun r => intervalDomainLift (u r) 0) t = G 0 from rfl, hG]
    simp only [hR_def, hCL_def, hU_def, hV_def]
    linarith
  · intro hmin
    have hWge : 0 ≤ W :=
      boundary_min_deriv2_rlimit_nonneg h01 hUwithin
        hmin hd1 hd2 hNeuU hUxxLim
    rw [show deriv (fun r => intervalDomainLift (u r) 0) t = G 0 from rfl, hG]
    simp only [hR_def, hCL_def, hU_def, hV_def]
    linarith
