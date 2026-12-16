-- Prove2me | solution 1 for Chemotaxis.Paper2.intervalDomain_Proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:46.877936+00:00
-- url     : https://prove2.me/submissions/225c3cca-9740-44a3-a285-2cb27b30d43e

import Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_43.hex_df.Def_Chemotaxis_Paper2_IntervalDomainLemma21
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension
import Theorems.hex_dd.hex_64.Thm_Chemotaxis_Paper2_intervalDomain_elliptic_power_preestimate
import Theorems.hex_5f.hex_34.Thm_Chemotaxis_Paper3_interval_elliptic_lower_bound_of_source_ge

set_option maxSynthPendingDepth 3

section
open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms (contDiffOn_two_hasDerivAt_pair)
namespace Chemotaxis.Paper3
noncomputable section
 theorem lift_eq_interior_from_ce62e3b82b (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
theorem intervalDomain_classical_v_lower_of_u_lower_at_time
    {p : CM2Params} {T t deltaU : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hdelta : 0 < deltaU)
    (hu : ∀ x : intervalDomainPoint, deltaU ≤ u t x) :
    ∀ x : intervalDomainPoint, p.ν / p.μ * deltaU ^ p.γ ≤ v t x := by
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  have hclosed := hreg.2.2.2.2.1 t ht
  obtain ⟨_hu_closed, hv_closed⟩ := hclosed
  obtain ⟨hv_c2, _hv_deriv0, _hv_deriv1⟩ := hv_closed
  have hneu := hreg.2.2.2.1 t ht
  obtain ⟨_hneu_u, hneu_v⟩ := hneu
  obtain ⟨hNeu0, hNeu1⟩ := hneu_v
  have hv_cont : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
    hv_c2.continuousOn
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact
      ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo
        (hv_c2.mono Set.Ioo_subset_Icc_self) hy).2).differentiableAt
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y
        = p.μ * intervalDomainLift (v t) y
          - p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hxy : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        ∈ intervalDomain.inside := hy
    have hpv := hsol.pde_v ht.1 ht.2 hxy
    rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (v t) hy, _root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
    have hlap : intervalDomain.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint)
        = deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      p.ν * deltaU ^ p.γ ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
    intro y hy
    have hyu : deltaU ≤ intervalDomainLift (u t) y := by
      rw [_root_.Chemotaxis.Paper3.lift_eq_interior_from_ce62e3b82b (u t) hy]
      exact hu ⟨y, Set.Ioo_subset_Icc_self hy⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdelta.le hyu p.hγ.le) p.hν.le
  have hlower := interval_elliptic_lower_bound_of_source_ge
    (V := intervalDomainLift (v t))
    (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
    (mu := p.μ) (c0 := p.ν * deltaU ^ p.γ)
    p.hμ hv_cont hd2 hPDE_v hSrc hNeu0 hNeu1
  intro x
  have hx := hlower x.1 x.2
  have hconst :
      (p.ν * deltaU ^ p.γ) / p.μ
        = p.ν / p.μ * deltaU ^ p.γ := by
    ring
  rw [hconst] at hx
  have hsimpa := hx
  simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ge_iff_le] at hsimpa ⊢; exact hsimpa
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineCoeffDecay Chemotaxis.IntervalCosineInversion
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Uniform positive lower bound for `lift (u τ)` on a closed time sub-interval
`[s,t] ⊂ (0,T)` jointly in time and space.**

For a positive classical solution and any `0 < s ≤ t < T`, there exists `δ > 0`
such that `δ ≤ intervalDomainLift (u τ) x` simultaneously for every `τ ∈ [s,t]`
and every `x ∈ [0,1]`.

Proof: conjunct (9) of the classical regularity bundle gives joint continuity of
`(τ,x) ↦ intervalDomainLift (u τ) x` on `Ioo 0 T ×ˢ Icc 0 1`; the compact closed
slab `Icc s t ×ˢ Icc 0 1` sits inside that open-by-closed slab, so the function
attains its minimum on the compact at some `(τ₀,x₀)`; closed-domain positivity
`u_pos'` (via `solution_lift_pos`) makes that minimum strictly positive. -/
theorem lift_u_uniformPositive_on_compact
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ τ ∈ Set.Icc s t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ intervalDomainLift (u τ) x := by
  classical
  -- (9) joint continuity of `(τ,x) ↦ lift (u τ) x` on `Ioo 0 T ×ˢ Icc 0 1`.
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) => intervalDomainLift (u τ) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.2.2).1
  -- compact slab `Icc s t ×ˢ Icc 0 1`.
  have hKcompact : IsCompact (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  -- inclusion `Icc s t ×ˢ Icc 0 1 ⊆ Ioo 0 T ×ˢ Icc 0 1`.
  have hsub : Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    refine ⟨⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 htT⟩, hx⟩
  -- restrict continuity to the compact slab.
  have hcontK : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (x : ℝ) => intervalDomainLift (u τ) x))
      (Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1) := hfield.mono hsub
  -- minimum of the (uncurried) continuous function on the nonempty compact.
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
    hKcompact.exists_isMinOn hKne hcontK
  -- the minimum value is positive: `q₀ = (τ₀, x₀)` with `τ₀ ∈ Ioo 0 T`,
  -- `x₀ ∈ Icc 0 1`, so `solution_lift_pos` applies.
  obtain ⟨τ₀, x₀⟩ := q₀
  obtain ⟨hτ₀_mem, hx₀_mem⟩ := hq₀_mem
  have hτ₀_open : τ₀ ∈ Set.Ioo (0 : ℝ) T :=
    ⟨lt_of_lt_of_le hs hτ₀_mem.1, lt_of_le_of_lt hτ₀_mem.2 htT⟩
  have hmin_pos : 0 < intervalDomainLift (u τ₀) x₀ :=
    solution_lift_pos hsol hτ₀_open x₀ hx₀_mem
  refine ⟨intervalDomainLift (u τ₀) x₀, hmin_pos, ?_⟩
  intro τ hτ x hx
  have hmem : (τ, x) ∈ Set.Icc s t ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hτ, hx⟩
  exact isMinOn_iff.mp hq₀_min (τ, x) hmem
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
theorem intervalDomain_solution_lift_v_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (v t) x := by
  obtain ⟨δ, hδ, hδu⟩ :=
    lift_u_uniformPositive_on_compact hsol ht0 (le_refl t) htT
  have hvlow := Chemotaxis.Paper3.intervalDomain_classical_v_lower_of_u_lower_at_time
      (p := p) (T := T) (t := t) (u := u) (v := v) hsol ⟨ht0, htT⟩ hδ
      (fun X => by
        have heq : intervalDomainLift (u t) X.1 = u t X := by
          by_cases hxmem : X.1 ∈ Set.Icc (0 : ℝ) 1
          · simp [intervalDomainLift, hxmem]
          · exact (hxmem X.2).elim
        rw [← heq]
        exact hδu t ⟨le_rfl, le_rfl⟩ X.1 X.2)
  intro x hx
  have hconst : 0 < p.ν / p.μ * δ ^ p.γ :=
    mul_pos (div_pos p.hν p.hμ) (Real.rpow_pos_of_pos hδ _)
  have hxlow := hvlow (⟨x, hx⟩ : intervalDomain.Point)
  have hlift : intervalDomainLift (v t) x = v t (⟨x, hx⟩ : intervalDomain.Point) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact hconst.trans_le hxlow
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped ENNReal Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainLemma21
noncomputable section
namespace Chemotaxis.Paper2
/-- The concrete interval measure integral agrees with the oriented integral
on the unit interval. -/
lemma intervalMeasure_integral_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ x, f x ∂ intervalMeasure 1) = ∫ x in (0 : ℝ)..1, f x := by
  simp only [intervalMeasure, Chemotaxis.IntervalDomain.intervalSet]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
/-- A continuous function on the compact unit interval belongs to every
finite real `L^q` space for the concrete interval measure. -/
lemma memLp_of_continuousOn_Icc
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (q : ℝ) :
    MemLp f (ENNReal.ofReal q) (intervalMeasure 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfm : AEStronglyMeasurable f (intervalMeasure 1) := by
    unfold intervalMeasure Chemotaxis.IntervalDomain.intervalSet
    exact hf.aestronglyMeasurable measurableSet_Icc
  refine MemLp.of_bound hfm C ?_
  unfold intervalMeasure Chemotaxis.IntervalDomain.intervalSet
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx
/-- For a positive continuous interval function, the concrete real `L^q`
seminorm is its usual integral power mean. -/
lemma intervalDomainLpNorm_eq_integral_rpow
    {q : ℝ} (hq : 0 < q) {f : intervalDomain.Point → ℝ}
    (hfcont : ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hfpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift f x) :
    intervalDomainLpNorm q f =
      (∫ x in (0 : ℝ)..1, intervalDomainLift f x ^ q) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := by simp
  have hfmeas : AEStronglyMeasurable (intervalDomainLift f) (intervalMeasure 1) := by
    unfold intervalMeasure Chemotaxis.IntervalDomain.intervalSet
    exact hfcont.aestronglyMeasurable measurableSet_Icc
  unfold intervalDomainLpNorm
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hqtop hfmeas,
    ENNReal.toReal_ofReal hq.le, intervalMeasure_integral_eq_intervalIntegral]
  simp only [one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp
  rw [abs_of_pos (hfpos x (by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx))]
/-- The second derivative of the classical chemical slice has zero integral,
by the two Neumann endpoint conditions. -/
lemma intervalDomain_v_secondDeriv_integral_eq_zero
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (∫ x in (0 : ℝ)..1,
      deriv (deriv (intervalDomainLift (v t))) x) = 0 := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).continuousOn.congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hV2deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv V) (deriv (deriv V) x) x := by
    intro x hx
    exact (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).2
  have hV2int : IntervalIntegrable (deriv (deriv V)) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hV2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  have hmain :
      (∫ x in (0 : ℝ)..1, (1 : ℝ) * deriv (deriv V) x) =
        -∫ x in (0 : ℝ)..1, (0 : ℝ) * deriv V x :=
    intervalFluxByParts_open continuous_const.continuousOn
      (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hdVcont)
      (fun x _ => hasDerivAt_const x (1 : ℝ)) hV2deriv
      intervalIntegrable_const hV2int hNeu0 hNeu1
  simpa [V] using hmain
/-- The integrated elliptic equation, including the endpoint exponent
`q = 1` needed by Proposition 2.1. -/
lemma intervalDomain_chemical_mass_identity
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    p.μ * (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x) =
      p.ν * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ p.γ) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hUint : IntervalIntegrable (fun x => U x ^ p.γ) volume 0 1 := by
    have hc : ContinuousOn (fun x => U x ^ p.γ) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hUcont.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    exact hc.intervalIntegrable
  have hVint : IntervalIntegrable V volume 0 1 := by
    have hc : ContinuousOn V (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hVcont
    exact hc.intervalIntegrable
  have hPDE :
      (∫ x in (0 : ℝ)..1, deriv (deriv V) x) =
        ∫ x in (0 : ℝ)..1, p.μ * V x - p.ν * U x ^ p.γ := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨hxIoc, hne⟩ := hx
    simp only [Set.mem_singleton_iff]
    by_contra hx1
    have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    apply hne
    simpa [V, U] using
      intervalDomain_v_xx_eq_reaction_lift hsol ht0 htT hxoo.1 hxoo.2
  have hlap := intervalDomain_v_secondDeriv_integral_eq_zero hsol ht0 htT
  have hsplit :
      (∫ x in (0 : ℝ)..1, p.μ * V x - p.ν * U x ^ p.γ) =
        p.μ * (∫ x in (0 : ℝ)..1, V x) -
          p.ν * (∫ x in (0 : ℝ)..1, U x ^ p.γ) := by
    rw [intervalIntegral.integral_sub (hVint.const_mul p.μ)
        (hUint.const_mul p.ν),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hPDE, hsplit] at hlap
  dsimp [V, U] at hlap ⊢
  linarith
/-- Sharp Hölder estimate for the source term in the elliptic multiplier
identity. -/
lemma intervalDomain_elliptic_source_holder
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 1 < q) :
    (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ p.γ *
          intervalDomainLift (v t) x ^ (q - 1)) ≤
      (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q) ^ ((q - 1) / q) *
        (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (p.γ * q)) ^ (1 / q) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let r : ℝ := q / (q - 1)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hr : 1 < r := by
    dsimp [r]
    rw [one_lt_div hq1]
    linarith
  have hconj : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    dsimp [r]
    field_simp [ne_of_gt hq1, ne_of_gt hqpos]
    ring
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hVpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < V x := by
    simpa [V] using intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hVrcont : ContinuousOn (fun x => V x ^ (q - 1)) (Set.Icc (0 : ℝ) 1) :=
    hVcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hVpos x hx)))
  have hUγcont : ContinuousOn (fun x => U x ^ p.γ) (Set.Icc (0 : ℝ) 1) :=
    hUcont.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
  have hVrmem : MemLp (fun x => V x ^ (q - 1)) (ENNReal.ofReal r)
      (intervalMeasure 1) := memLp_of_continuousOn_Icc hVrcont r
  have hUγmem : MemLp (fun x => U x ^ p.γ) (ENNReal.ofReal q)
      (intervalMeasure 1) := memLp_of_continuousOn_Icc hUγcont q
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := intervalMeasure 1)
    (f := fun x => V x ^ (q - 1)) (g := fun x => U x ^ p.γ)
    hconj hVrmem hUγmem
  have hleft :
      (∫ x, ‖V x ^ (q - 1)‖ * ‖U x ^ p.γ‖ ∂intervalMeasure 1) =
        ∫ x in (0 : ℝ)..1, U x ^ p.γ * V x ^ (q - 1) := by
    rw [intervalMeasure_integral_eq_intervalIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    dsimp
    rw [abs_of_pos (Real.rpow_pos_of_pos (hVpos x hxIcc) _),
      abs_of_pos (Real.rpow_pos_of_pos (hUpos x hxIcc) _)]
    ring
  have hVpow :
      (∫ x, ‖V x ^ (q - 1)‖ ^ r ∂intervalMeasure 1) =
        ∫ x in (0 : ℝ)..1, V x ^ q := by
    rw [intervalMeasure_integral_eq_intervalIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    dsimp
    rw [abs_of_pos (Real.rpow_pos_of_pos (hVpos x hxIcc) _),
      ← Real.rpow_mul (hVpos x hxIcc).le]
    dsimp [r]
    congr 1
    field_simp [ne_of_gt hq1]
  have hUpow :
      (∫ x, ‖U x ^ p.γ‖ ^ q ∂intervalMeasure 1) =
        ∫ x in (0 : ℝ)..1, U x ^ (p.γ * q) := by
    rw [intervalMeasure_integral_eq_intervalIntegral]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    dsimp
    rw [abs_of_pos (Real.rpow_pos_of_pos (hUpos x hxIcc) _),
      ← Real.rpow_mul (hUpos x hxIcc).le]
  have hrinv : 1 / r = (q - 1) / q := by
    dsimp [r]
    field_simp [ne_of_gt hq1, ne_of_gt hqpos]
  rw [hleft, hVpow, hUpow, hrinv] at hholder
  simpa [V, U, mul_comm] using hholder
/-- Scalar cancellation behind the sharp elliptic `L^q` estimate. -/
lemma rpow_root_le_ratio_of_holder
    {mu nu q Iv Iu : ℝ} (hmu : 0 < mu) (hnu : 0 < nu) (hq : 1 < q)
    (hIv : 0 ≤ Iv) (hIu : 0 ≤ Iu)
    (hpre : mu * Iv ≤
      nu * (Iv ^ ((q - 1) / q) * Iu ^ (1 / q))) :
    Iv ^ (1 / q) ≤ (nu / mu) * Iu ^ (1 / q) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  by_cases hIv0 : Iv = 0
  · subst Iv
    rw [Real.zero_rpow (one_div_pos.mpr hqpos).ne']
    exact mul_nonneg (div_pos hnu hmu).le (Real.rpow_nonneg hIu _)
  have hIvpos : 0 < Iv := lt_of_le_of_ne hIv (Ne.symm hIv0)
  have hBpos : 0 < Iv ^ ((q - 1) / q) :=
    Real.rpow_pos_of_pos hIvpos _
  have hpre' : mu * Iv ≤
      (nu * Iu ^ (1 / q)) * Iv ^ ((q - 1) / q) := by
    calc
      mu * Iv ≤ nu * (Iv ^ ((q - 1) / q) * Iu ^ (1 / q)) := hpre
      _ = (nu * Iu ^ (1 / q)) * Iv ^ ((q - 1) / q) := by ring
  have hdiv : mu * Iv / Iv ^ ((q - 1) / q) ≤ nu * Iu ^ (1 / q) :=
    (div_le_iff₀ hBpos).2 hpre'
  have hquot : Iv / Iv ^ ((q - 1) / q) = Iv ^ (1 / q) := by
    calc
      Iv / Iv ^ ((q - 1) / q) = Iv ^ (1 : ℝ) / Iv ^ ((q - 1) / q) := by
        rw [Real.rpow_one]
      _ = Iv ^ (1 - (q - 1) / q) :=
        (Real.rpow_sub hIvpos 1 ((q - 1) / q)).symm
      _ = Iv ^ (1 / q) := by
        congr 1
        field_simp [ne_of_gt hqpos]
        ring
  have hmu_root : mu * Iv ^ (1 / q) ≤ nu * Iu ^ (1 / q) := by
    rw [← hquot]
    simpa [mul_div_assoc] using hdiv
  rw [show (nu / mu) * Iu ^ (1 / q) =
      (nu * Iu ^ (1 / q)) / mu by ring]
  exact (le_div_iff₀ hmu).2 (by simpa [mul_comm] using hmu_root)
/-- Sharp integral-power form of the elliptic resolver estimate for `q > 1`. -/
lemma intervalDomain_elliptic_rpow_root_le
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 1 < q) :
    (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q) ^ (1 / q) ≤
      (p.ν / p.μ) *
        (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (p.γ * q)) ^ (1 / q) := by
  let Iv : ℝ := ∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x ^ q
  let Iu : ℝ := ∫ x in (0 : ℝ)..1,
    intervalDomainLift (u t) x ^ (p.γ * q)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVpos := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < intervalDomainLift (u t) x := fun x hx => solution_lift_pos hsol ht x hx
  have hIv : 0 ≤ Iv := by
    dsimp [Iv]
    exact intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      Real.rpow_nonneg (hVpos x hx).le _
  have hIu : 0 ≤ Iu := by
    dsimp [Iu]
    exact intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
      Real.rpow_nonneg (hUpos x hx).le _
  have hpre := intervalDomain_elliptic_power_preestimate hsol ht0 htT hq
  have hholder := intervalDomain_elliptic_source_holder hsol ht0 htT hq
  have hsharp : p.μ * Iv ≤
      p.ν * (Iv ^ ((q - 1) / q) * Iu ^ (1 / q)) := by
    calc
      p.μ * Iv ≤ p.ν * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ p.γ *
            intervalDomainLift (v t) x ^ (q - 1)) := by
        simpa [Iv] using hpre
      _ ≤ p.ν * (Iv ^ ((q - 1) / q) * Iu ^ (1 / q)) := by
        exact mul_le_mul_of_nonneg_left (by simpa [Iv, Iu] using hholder) p.hν.le
  simpa [Iv, Iu] using
    rpow_root_le_ratio_of_holder p.hμ p.hν hq hIv hIu hsharp
/-- The `L^q` norm of the pointwise power source is the corresponding
`γq` integral power mean of the lifted solution slice. -/
lemma intervalDomainLpNorm_solution_power_eq
    {p : CM2Params} {T t q : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) (hq : 0 < q) :
    intervalDomainLpNorm q (fun X => (u t X) ^ p.γ) =
      (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (p.γ * q)) ^ (1 / q) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let F : intervalDomain.Point → ℝ := fun X => (u t X) ^ p.γ
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hFlift : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift F x = U x ^ p.γ := by
    intro x hx
    simp [F, U, intervalDomainLift, hx]
  have hFcont : ContinuousOn (intervalDomainLift F) (Set.Icc (0 : ℝ) 1) := by
    exact (hUcont.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).congr
        (fun x hx => hFlift x hx)
  have hFpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift F x := by
    intro x hx
    rw [hFlift x hx]
    exact Real.rpow_pos_of_pos (hUpos x hx) _
  rw [show intervalDomainLpNorm q (fun X => (u t X) ^ p.γ) =
      intervalDomainLpNorm q F by rfl,
    intervalDomainLpNorm_eq_integral_rpow hq hFcont hFpos]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
  dsimp
  rw [hFlift x hxIcc, ← Real.rpow_mul (hUpos x hxIcc).le]
end Chemotaxis.Paper2
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped ENNReal Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainLemma21
open Chemotaxis

theorem solution (p : CM2Params) :
    Proposition_2_1 intervalDomain p intervalDomainSemigroupEstimateData := by
  intro T _hT u v hsol q hq t ht0 htT
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVcont : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hVpos := intervalDomain_solution_lift_v_pos_Icc hsol ht0 htT
  change intervalDomainLpNorm q (v t) ≤
    (p.ν / p.μ) * intervalDomainLpNorm q (fun x => (u t x) ^ p.γ)
  rw [intervalDomainLpNorm_eq_integral_rpow hqpos hVcont hVpos,
    intervalDomainLpNorm_solution_power_eq hsol ht0 htT hqpos]
  rcases eq_or_lt_of_le hq with rfl | hqgt
  · have hmass := intervalDomain_chemical_mass_identity hsol ht0 htT
    norm_num [one_div] at hmass ⊢
    rw [show (p.ν / p.μ) *
        (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ p.γ) =
      (p.ν * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ p.γ)) / p.μ by ring]
    exact le_of_eq ((eq_div_iff p.hμ.ne').2 (by simpa [mul_comm] using hmass))
  · exact intervalDomain_elliptic_rpow_root_le hsol ht0 htT hqgt
