-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMChiNonpos.interior_max_point_of_solution_M
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:52.650847+00:00
-- url     : https://prove2.me/submissions/5d963953-03d7-4cf4-9f74-58f99e49e421

import Definitions.hex_14.hex_c7.Def_Chemotaxis_Paper2_IntervalDomainMChemDivBoundaryLimit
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
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- **Second-derivative test at a local minimum.**  If `f` is
differentiable near `x`, its derivative has derivative `D` at `x`, and
`x` is a local minimum of `f`, then `0 ≤ D`. -/
theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {x D : ℝ}
    (hmin : IsLocalMin f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    0 ≤ D := by
  by_contra hD
  push Not at hD
  -- The derivative vanishes at the local minimum.
  have hf'0 : deriv f x = 0 := hmin.deriv_eq_zero
  -- The slope of `deriv f` at `x` tends to `D < 0`; to the right of `x`
  -- this forces `deriv f y < 0`.
  have hslope : Filter.Tendsto (slope (deriv f) x)
      (nhdsWithin x {x}ᶜ) (nhds D) :=
    hasDerivAt_iff_tendsto_slope.mp hf''
  have hev : ∀ᶠ y in nhdsWithin x {x}ᶜ,
      slope (deriv f) x y < D / 2 :=
    hslope.eventually_lt_const (by linarith)
  have hIoi_sub : Set.Ioi x ⊆ ({x}ᶜ : Set ℝ) := fun y hy =>
    Set.mem_compl_singleton_iff.mpr (ne_of_gt hy)
  have hev' : ∀ᶠ y in nhdsWithin x (Set.Ioi x),
      slope (deriv f) x y < D / 2 :=
    hev.filter_mono (nhdsWithin_mono x hIoi_sub)
  have hneg : ∀ᶠ y in nhdsWithin x (Set.Ioi x), deriv f y < 0 := by
    filter_upwards [hev', self_mem_nhdsWithin] with y hy hyI
    have hyx : 0 < y - x := sub_pos.mpr hyI
    have hslope_eq : slope (deriv f) x y = deriv f y / (y - x) := by
      rw [slope_def_field, hf'0]
      ring
    rw [hslope_eq] at hy
    have hD2 : D / 2 < 0 := by linarith
    have := (div_lt_iff₀ hyx).mp (lt_trans hy hD2)
    linarith [this]
  -- Extract concrete radii from the three eventual facts.
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hneg
  have hboth : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y ∧ f x ≤ f y :=
    hdiff.and hmin
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨ε, hε, hball⟩ := hboth
  set η : ℝ := min ((u - x) / 2) (ε / 2) with hη_def
  have hux : 0 < u - x := sub_pos.mpr hu_mem
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  -- All points of `[x, x+η]` are differentiable and ≥ f x.
  have hIcc_props : ∀ y ∈ Set.Icc x (x + η),
      DifferentiableAt ℝ f y ∧ f x ≤ f y := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : η ≤ ε / 2 := min_le_right _ _
      linarith [hy.1, hy.2]
    · linarith [hy.1, hy.2, hε]
  -- `deriv f < 0` on the open part.
  have hderiv_neg : ∀ y ∈ Set.Ioo x (x + η), deriv f y < 0 := by
    intro y hy
    apply hu_sub
    have : η ≤ (u - x) / 2 := min_le_left _ _
    exact ⟨hy.1, by linarith [hy.2]⟩
  -- Strict decrease on `[x, x+η]` contradicts the local minimum.
  have hcont : ContinuousOn f (Set.Icc x (x + η)) := fun y hy =>
    ((hIcc_props y hy).1.continuousAt).continuousWithinAt
  have hanti : StrictAntiOn f (Set.Icc x (x + η)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro y hy
    rw [interior_Icc] at hy
    exact hderiv_neg y hy
  have hlt : f (x + η) < f x :=
    hanti (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  have hge : f x ≤ f (x + η) :=
    (hIcc_props (x + η) (Set.right_mem_Icc.mpr (by linarith))).2
  linarith
/-- **Second-derivative test at a local maximum** (negation of the
minimum version). -/
theorem deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x D : ℝ}
    (hmax : IsLocalMax f x)
    (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf'' : HasDerivAt (deriv f) D x) :
    D ≤ 0 := by
  have hminneg : IsLocalMin (fun y => -f y) x := hmax.neg
  have hdiffneg : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z => -f z) y :=
    hdiff.mono (fun y hy => hy.neg)
  have hf''neg : HasDerivAt (deriv (fun z => -f z)) (-D) x := by
    have heq : deriv (fun z => -f z) = fun y => -deriv f y :=
      funext (fun y => deriv.neg)
    rw [heq]
    exact hf''.neg
  linarith [deriv2_nonneg_of_isLocalMin hminneg hdiffneg hf''neg]
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MinPersistenceAtoms (elliptic_sup_bound deriv2_nonpos_of_isLocalMax contDiffOn_two_hasDerivAt_pair)
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
/-- The zero-extension lift attains a local maximum (over `ℝ`) at an interior
spatial argmax. -/
theorem intervalDomainLift_isLocalMax_of_argmax
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    IsLocalMax (intervalDomainLift u) x.1 := by
  have hxIcc : x.1 ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hint
  have hlift_x : intervalDomainLift u x.1 = u x := by
    rw [intervalDomainLift, dif_pos hxIcc]
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo.mem_nhds hint, fun y hy => ?_⟩
  have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hy
  rw [hlift_x, intervalDomainLift, dif_pos hyIcc]
  exact hmax ⟨y, hyIcc⟩
/-- **Vanishing spatial derivative at an interior argmax.** -/
theorem interior_argmax_deriv_zero
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (intervalDomainLift u) x.1) :
    HasDerivAt (intervalDomainLift u) 0 x.1 := by
  have hlm := intervalDomainLift_isLocalMax_of_argmax hmax hint
  have hz : deriv (intervalDomainLift u) x.1 = 0 := hlm.deriv_eq_zero
  have := hdiff.hasDerivAt
  rwa [hz] at this
/-- **Nonpositive second derivative at an interior argmax.** -/
theorem interior_argmax_deriv2_nonpos
    {u : intervalDomainPoint → ℝ} {x : intervalDomainPoint}
    (hmax : ∀ y, u y ≤ u x) (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift u) (Set.Ioo (0 : ℝ) 1)) :
    deriv (deriv (intervalDomainLift u)) x.1 ≤ 0 := by
  have hlm := intervalDomainLift_isLocalMax_of_argmax hmax hint
  have hdiff_ev : ∀ᶠ y in nhds x.1, DifferentiableAt ℝ (intervalDomainLift u) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hint] with y hy
    exact (hu_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hf'' := (contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).2
  exact deriv2_nonpos_of_isLocalMax hlm hdiff_ev hf''
/-- **Flux coefficient `≤ 0` when `v_xx ≤ 0`.**  Both summands of the
critical-point flux coefficient `G = −β(1+v)^{−β−1}v_x² + (1+v)^{−β}v_xx`
are nonpositive: the first because `β, (1+v)^{−β−1}, v_x² ≥ 0`, the second
because `(1+v)^{−β} > 0` and `v_xx ≤ 0`. -/
theorem flux_coeff_nonpos
    {β v vx vxx : ℝ} (hβ : 0 ≤ β) (hv_nn : 0 ≤ v) (hvxx : vxx ≤ 0) :
    -β * (1 + v) ^ (-β - 1) * vx ^ 2 + (1 + v) ^ (-β) * vxx ≤ 0 := by
  have hpos : (0:ℝ) < 1 + v := by linarith
  have ht1 : -β * (1 + v) ^ (-β - 1) * vx ^ 2 ≤ 0 := by
    have h1 : 0 ≤ β * ((1 + v) ^ (-β - 1) * vx ^ 2) :=
      mul_nonneg hβ (mul_nonneg (Real.rpow_pos_of_pos hpos _).le (sq_nonneg vx))
    have heq : -β * (1 + v) ^ (-β - 1) * vx ^ 2
        = -(β * ((1 + v) ^ (-β - 1) * vx ^ 2)) := by ring
    rw [heq]; linarith
  have ht2 : (1 + v) ^ (-β) * vxx ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hpos _).le hvxx
  linarith
/-- **Max-point PDE estimate (abstract form).**  At a spatial argmax (so
`uxx ≤ 0`) where the chemotaxis flux is `≤ 0`, with `χ₀ ≤ 0`, the parabolic
time derivative obeys the clean Hamilton upper slope `uT ≤ m·(a − b·m^α)`. -/
theorem max_point_estimate
    {χ₀ a b α m uxx cd uT : ℝ}
    (hχ : χ₀ ≤ 0) (huxx : uxx ≤ 0) (hcd_nonpos : cd ≤ 0)
    (hpde : uT = uxx - χ₀ * cd + m * (a - b * m ^ α)) :
    uT ≤ m * (a - b * m ^ α) := by
  have h1 : 0 ≤ χ₀ * cd := by
    have h := mul_nonneg (neg_nonneg.2 hχ) (neg_nonneg.2 hcd_nonpos)
    rwa [neg_mul_neg] at h
  rw [hpde]; linarith
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonpos
 theorem lift_eq_interior (f : intervalDomainPoint → ℝ)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLift f y = f ⟨y, Set.Ioo_subset_Icc_self hy⟩ := by
  rw [intervalDomainLift, dif_pos (Set.Ioo_subset_Icc_self hy)]
end Chemotaxis.Paper2.IntervalDomainMChiNonpos
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Chemotaxis.Paper2.IntervalDomainMMinPersistence
open Set
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMChiNonpos

theorem solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
        (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
  have htmem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  obtain ⟨hC2, _, _, hNeu, hClosed, _, _⟩ := hsol.regularity
  have hu_c2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).1
  have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hC2 t htmem).2
  have hv_cont : ContinuousOn (intervalDomainLift (v t))
      (Set.Icc (0 : ℝ) 1) := (hClosed t htmem).2.1.continuousOn
  have hNeu0 : Tendsto (deriv (intervalDomainLift (v t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := (hNeu t htmem).2.1
  have hNeu1 : Tendsto (deriv (intervalDomainLift (v t)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := (hNeu t htmem).2.2
  have hu_pos : ∀ y, 0 < u t y := fun y => hsol.u_pos_prime ht0 htT
  have hv_nn : ∀ y, 0 ≤ intervalDomainLift (v t) y := by
    intro y
    unfold intervalDomainLift
    split_ifs
    · exact hsol.v_nonneg ht0 htT
    · exact le_rfl
  have hux_lift : intervalDomainLift (u t) x.1 = u t x := by
    rw [lift_eq_interior (u t) hint]
  have hM_nonneg : 0 ≤ intervalDomainLift (u t) x.1 := by
    rw [hux_lift]
    exact (hu_pos x).le
  have hu_le_int : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) y ≤ intervalDomainLift (u t) x.1 := by
    intro y hy
    rw [lift_eq_interior (u t) hy, hux_lift]
    exact hmax _
  have hu_nonneg_int : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ intervalDomainLift (u t) y := by
    intro y hy
    rw [lift_eq_interior (u t) hy]
    exact (hu_pos _).le
  have hPDE_v : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    have hpv := hsol.pde_v ht0 htT
      (show (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) ∈
        intervalDomainM.inside from hy)
    rw [lift_eq_interior (v t) hy, lift_eq_interior (u t) hy]
    have hlap : intervalDomainM.laplacian (v t)
        (⟨y, Set.Ioo_subset_Icc_self hy⟩ : intervalDomainPoint) =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap] at hpv
    linarith [hpv]
  set B : ℝ := p.ν * intervalDomainLift (u t) x.1 ^ p.γ with hBdef
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg p.hν.le (Real.rpow_nonneg hM_nonneg _)
  have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift (v t)) y := by
    intro y hy
    exact (hv_c2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2).differentiableAt
  have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      |p.ν * intervalDomainLift (u t) y ^ p.γ| ≤ B := by
    intro y hy
    have huy_nn := hu_nonneg_int y hy
    have hpow : intervalDomainLift (u t) y ^ p.γ ≤
        intervalDomainLift (u t) x.1 ^ p.γ :=
      Real.rpow_le_rpow huy_nn (hu_le_int y hy) p.hγ.le
    have hnn : 0 ≤ p.ν * intervalDomainLift (u t) y ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg huy_nn _)
    rw [abs_of_nonneg hnn, hBdef]
    exact mul_le_mul_of_nonneg_left hpow p.hν.le
  have hv_bound := elliptic_sup_bound (w := intervalDomainLift (v t))
    (Src := fun y => p.ν * intervalDomainLift (u t) y ^ p.γ)
    (μ := p.μ) (B := B) p.hμ hv_cont hd1 hd2 hPDE_v hSrc hNeu0 hNeu1
  have hvx_le : intervalDomainLift (v t) x.1 ≤ B / p.μ :=
    hv_bound x.1 (Set.Ioo_subset_Icc_self hint)
  have hμv_le : p.μ * intervalDomainLift (v t) x.1 ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ p.hμ).mp hvx_le
  have hvxx_nonpos : deriv (deriv (intervalDomainLift (v t))) x.1 ≤ 0 := by
    rw [hPDE_v x.1 hint, ← hBdef]
    linarith
  have hux0 := interior_argmax_deriv_zero hmax hint
    ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hu_c2 hint).1.differentiableAt)
  have hG_nonpos := flux_coeff_nonpos (β := p.β)
    (v := intervalDomainLift (v t) x.1)
    (vx := deriv (intervalDomainLift (v t)) x.1)
    (vxx := deriv (deriv (intervalDomainLift (v t))) x.1)
    p.hβ (hv_nn x.1) hvxx_nonpos
  have hrep : classicalChemDivMPhysicalRep p u v t x.1 =
      intervalDomainLift (u t) x.1 ^ p.m *
        (-p.β * (1 + intervalDomainLift (v t) x.1) ^ (-p.β - 1) *
            deriv (intervalDomainLift (v t)) x.1 ^ 2 +
          (1 + intervalDomainLift (v t) x.1) ^ (-p.β) *
            deriv (deriv (intervalDomainLift (v t))) x.1) := by
    simp only [classicalChemDivMPhysicalRep]
    rw [hux0.deriv, hPDE_v x.1 hint]
    ring
  have hcd_eq := intervalDomainMChemotaxisDiv_eq_physicalRep_interior
    hsol ht0 htT hint
  have hcd_nonpos : intervalDomainChemotaxisDivM p (u t) (v t) x ≤ 0 := by
    have hx : (⟨x.1, Set.Ioo_subset_Icc_self hint⟩ : intervalDomainPoint) = x :=
      Subtype.ext rfl
    rw [← hx, hcd_eq, hrep]
    exact mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg hM_nonneg _) hG_nonpos
  have huxx := interior_argmax_deriv2_nonpos hmax hint hu_c2
  have hpde' : intervalDomain.timeDeriv u t x =
      deriv (deriv (intervalDomainLift (u t))) x.1 -
        p.χ₀ * intervalDomainChemotaxisDivM p (u t) (v t) x +
          intervalDomainLift (u t) x.1 *
            (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
    rw [hux_lift]
    exact hsol.pde_u ht0 htT hint
  exact max_point_estimate hχ huxx hcd_nonpos hpde'
