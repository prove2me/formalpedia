-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainCorollary21.intervalDomain_Corollary_2_1_terminalWindow
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:10:59.282149+00:00
-- url     : https://prove2.me/submissions/2421a7cd-cb16-438b-8e38-8c53902fa139

import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Definitions.hex_a2.hex_ac.Def_Chemotaxis_PDE_Interval_IntervalFullKernelBoundaryRegularity
import Definitions.hex_6a.hex_06.Def_Chemotaxis_PDE_Interval_IntervalUnderIntegralLeibniz
import Definitions.hex_e7.hex_08.Def_Chemotaxis_Paper2_IntervalDomainCorollary21
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_2b.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainL2EnergyInequality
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
import Theorems.hex_d5.hex_60.Thm_Chemotaxis_IntervalDomainExistence_MoserAgmonInequality_agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap
import Theorems.hex_05.hex_f3.Thm_Chemotaxis_Paper2_IntervalDomainLpBootstrapEnergyInequality_intervalDomain_LpBootstrapEnergyInequality_of_regularity

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma AbstractLpBootstrapHypothesis.initial_lp_bound
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u : ℝ → D.Point → ℝ} {N T rho p0 : ℝ}
    (h : AbstractLpBootstrapHypothesis D u N T rho p0) :
    LpPowerBoundedBefore D p0 T u :=
  h.2.2.2
/-- Helper: under continuous `M` on `(0, T)` and the pointwise-nonpositive-derivative
hypothesis above a threshold, the threshold persists backwards through `(0, t₀]`
whenever it is exceeded at `t₀`.  Proved by a `sSup` closed-set argument plus
Mathlib's `antitoneOn_of_deriv_nonpos`. -/
lemma threshold_persists_below_of_hasDerivAt_nonpos
    {M : ℝ → ℝ} {t₀ threshold T : ℝ}
    (ht₀_pos : 0 < t₀) (ht₀_T : t₀ < T)
    (hM_cont : ContinuousOn M (Set.Ioo 0 T))
    (hM_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T, threshold < M t →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt M d t)
    (hM_t₀ : threshold < M t₀) :
    ∀ t ∈ Set.Ioc (0 : ℝ) t₀, threshold < M t := by
  have _ := ht₀_pos
  intro t ht
  obtain ⟨ht_pos, ht_le⟩ := ht
  by_contra h_le
  push Not at h_le
  -- h_le : M t ≤ threshold; M t₀ > threshold ⇒ t ≠ t₀
  have ht_lt_t₀ : t < t₀ := by
    rcases lt_or_eq_of_le ht_le with h | h
    · exact h
    · exfalso
      rw [h] at h_le
      linarith
  -- Closed bounded nonempty set S of times in [t, t₀] where M ≤ threshold
  set S : Set ℝ := Set.Icc t t₀ ∩ M ⁻¹' Set.Iic threshold with hS_def
  have ht_in_S : t ∈ S := ⟨⟨le_refl t, ht_le⟩, h_le⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun s hs => hs.1.2⟩
  have hS_ne : S.Nonempty := ⟨t, ht_in_S⟩
  -- M continuous on Icc t t₀ via restriction
  have hIcc_sub_Ioo : Set.Icc t t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos h1, lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc : ContinuousOn M (Set.Icc t t₀) := hM_cont.mono hIcc_sub_Ioo
  -- S is closed
  have hS_closed : IsClosed S :=
    hM_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- Sup of S is in S (closed bounded nonempty in ℝ)
  set s_star := sSup S with hs_star_def
  have hs_star_mem : s_star ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  obtain ⟨⟨hs_star_t_le, hs_star_le_t₀⟩, hs_star_M_raw⟩ := hs_star_mem
  have hs_star_M : M s_star ≤ threshold := hs_star_M_raw
  -- s_star < t₀ since M s_star ≤ threshold < M t₀
  have hs_star_lt_t₀ : s_star < t₀ := by
    rcases lt_or_eq_of_le hs_star_le_t₀ with h | h
    · exact h
    · exfalso
      rw [h] at hs_star_M
      linarith
  -- For s ∈ Ioc s_star t₀, M s > threshold (else s ∈ S, contradicting sup)
  have hM_gt_on_Ioc :
      ∀ s ∈ Set.Ioc s_star t₀, threshold < M s := by
    intro s ⟨hs_gt, hs_le⟩
    by_contra hM_le
    push Not at hM_le
    have hs_in_S : s ∈ S := ⟨⟨le_trans hs_star_t_le hs_gt.le, hs_le⟩, hM_le⟩
    have := le_csSup hS_bdd hs_in_S
    linarith
  -- Apply antitoneOn_of_deriv_nonpos on Icc s_star t₀
  have hConvex : Convex ℝ (Set.Icc s_star t₀) := convex_Icc _ _
  have hIcc_sub_Ioo' : Set.Icc s_star t₀ ⊆ Set.Ioo (0 : ℝ) T := fun s ⟨h1, h2⟩ =>
    ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le h1),
      lt_of_le_of_lt h2 ht₀_T⟩
  have hM_cont_Icc' : ContinuousOn M (Set.Icc s_star t₀) :=
    hM_cont.mono hIcc_sub_Ioo'
  -- For each t' ∈ interior Icc s_star t₀ = Ioo s_star t₀: M > threshold, hence
  -- DifferentiableAt M t' with deriv ≤ 0.
  have hM_deriv_Ioo :
      ∀ t' ∈ Set.Ioo s_star t₀,
        DifferentiableAt ℝ M t' ∧ deriv M t' ≤ 0 := by
    intro t' ht'
    have ht'_in_Ioc : t' ∈ Set.Ioc s_star t₀ := ⟨ht'.1, ht'.2.le⟩
    have ht'_gt : threshold < M t' := hM_gt_on_Ioc t' ht'_in_Ioc
    have ht'_in_Ioo : t' ∈ Set.Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ht_pos (le_trans hs_star_t_le ht'.1.le),
        lt_of_lt_of_le ht'.2 ht₀_T.le⟩
    obtain ⟨d, hd_nonpos, hd⟩ := hM_deriv t' ht'_in_Ioo ht'_gt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hd_nonpos
  have hDiff_Ioo : DifferentiableOn ℝ M (Set.Ioo s_star t₀) := fun t' ht' =>
    (hM_deriv_Ioo t' ht').1.differentiableWithinAt
  have hDeriv_nonpos : ∀ t' ∈ interior (Set.Icc s_star t₀), deriv M t' ≤ 0 := by
    intro t' ht'
    rw [interior_Icc] at ht'
    exact (hM_deriv_Ioo t' ht').2
  have hAntitone : AntitoneOn M (Set.Icc s_star t₀) := by
    apply antitoneOn_of_deriv_nonpos hConvex hM_cont_Icc'
    · rw [interior_Icc]
      exact hDiff_Ioo
    · exact hDeriv_nonpos
  -- Apply antitone at s_star and t₀
  have : M t₀ ≤ M s_star := hAntitone
    (Set.left_mem_Icc.mpr hs_star_le_t₀)
    (Set.right_mem_Icc.mpr hs_star_le_t₀)
    hs_star_le_t₀
  linarith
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
/-- On `intervalDomain = [0,1]`, an L^q power bound gives an L^p power bound
for `1 < p ≤ q`, provided the solution is nonnegative and the two power traces
are interval-integrable on each time slice. -/
theorem intervalDomain_LpPowerBoundedBefore_mono_of_integrable_nonneg
    {u : ℝ → intervalDomain.Point → ℝ} {T p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q)
    (hu_nonneg :
      ∀ t, 0 < t → t < T → ∀ x : intervalDomain.Point, 0 ≤ u t x)
    (hp_int :
      ∀ t, 0 < t → t < T →
        IntervalIntegrable
          (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ p))
          MeasureTheory.volume 0 1)
    (hq_int :
      ∀ t, 0 < t → t < T →
        IntervalIntegrable
          (intervalDomainLift (fun x : intervalDomain.Point => (u t x) ^ q))
          MeasureTheory.volume 0 1)
    (hq_bound : LpPowerBoundedBefore intervalDomain q T u) :
    LpPowerBoundedBefore intervalDomain p T u := by
  rcases hq_bound with ⟨Cq, hCq⟩
  refine ⟨Cq + 1, ?_⟩
  intro t ht0 htT
  have hp_nonneg : 0 ≤ p := le_trans zero_le_one hp.le
  have hpoint :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ p) x ≤
          intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ q) x + 1 := by
    intro x hx
    simp only [intervalDomainLift, dif_pos hx]
    exact rpow_le_one_add_rpow_of_nonneg_of_le
      (hu_nonneg t ht0 htT ⟨x, hx⟩) hp_nonneg hpq
  have hmono :
      (∫ x in (0 : ℝ)..1,
          intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ p) x) ≤
        (∫ x in (0 : ℝ)..1,
          intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ q) x) + 1 := by
    have hle :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hp_int t ht0 htT)
        ((hq_int t ht0 htT).add intervalIntegrable_const)
        hpoint
    have hadd :
        ∫ x in (0 : ℝ)..1,
            (intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ q) x + 1) =
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ q) x) + 1 := by
      rw [intervalIntegral.integral_add (hq_int t ht0 htT) intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num [smul_eq_mul]
    simpa [hadd] using hle
  have hq_t : intervalDomain.integral (fun x => (u t x) ^ q) ≤ Cq :=
    hCq t ht0 htT
  have hq_t_int :
      (∫ x in (0 : ℝ)..1,
          intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ q) x) ≤ Cq := by
    simpa [intervalDomain, intervalDomainIntegral] using hq_t
  have htarget :
      (∫ x in (0 : ℝ)..1,
          intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ q) x) + 1 ≤
        Cq + 1 := by
    linarith
  change
    (∫ x in (0 : ℝ)..1,
        intervalDomainLift (fun y : intervalDomain.Point => (u t y) ^ p) x) ≤ Cq + 1
  exact le_trans hmono htarget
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
open MeasureTheory Set
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
/-- Rewrite a subtype power integral as the corresponding lift power integral. -/
theorem intervalDomain_integral_rpow_eq_lift_integral
    {q : ℝ} {f : intervalDomain.Point → ℝ} :
    intervalDomain.integral (fun x => f x ^ q) =
      ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q := by
  change (∫ y in (0 : ℝ)..1,
      intervalDomainLift (fun x : intervalDomain.Point => f x ^ q) y) =
    ∫ y in (0 : ℝ)..1, (intervalDomainLift f y) ^ q
  refine intervalIntegral.integral_congr ?_
  intro y hy
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
  simp [intervalDomainLift, hyIcc]
end Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
end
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
end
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
theorem intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
    {params : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (ht0 : 0 < t) (htT : t < T) :
    0 ≤ intervalDomainLpWeightedGradientDissipation pExp u t := by
  unfold intervalDomainLpWeightedGradientDissipation
  change 0 ≤ intervalDomainIntegral _
  unfold intervalDomainIntegral
  refine intervalIntegral.integral_nonneg (by norm_num) (fun y hy => ?_)
  have hu_pos : 0 < u t (⟨y, hy⟩ : intervalDomain.Point) :=
    hsol.u_pos_prime ht0 htT
  simp only [intervalDomainLift, dif_pos hy, intervalDomain, intervalDomainGradNorm]
  exact mul_nonneg (Real.rpow_nonneg hu_pos.le _) (sq_nonneg _)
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
end Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
end
end

section
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalDomainExistence.IntervalAgmonInterpolation
open scoped Interval
noncomputable section
namespace Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
/-- A before-horizon bound restricts to a terminal subwindow. -/
theorem lpPowerBoundedOnTerminalWindow_of_boundedBefore
    {D : BoundedDomainData} {pExp T : ℝ}
    {u : ℝ → D.Point → ℝ}
    (h : LpPowerBoundedBefore D pExp T u) :
    LpPowerBoundedOnTerminalWindow D pExp T u := by
  rcases h with ⟨C, hC⟩
  intro s hs0 _hsT
  refine ⟨C, ?_⟩
  intro t ht htT
  exact hC t (lt_of_lt_of_le hs0 ht) htT
/-- Agmon absorption turns the abstract bootstrap energy inequality into a
scalar linear damping inequality at every exponent above the seed. -/
theorem intervalDomain_bootstrap_linear_damping_of_energy
    {params : CM2Params} {T rho p0 pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (params.N : ℝ) T rho p0)
    (henergy : LpBootstrapEnergyInequality intervalDomain u T rho p0)
    (hpExp : p0 ≤ pExp) :
    ∃ B > 0, ∃ D, ∀ t, 0 < t → t < T →
      (1 / pExp) *
          deriv (fun τ =>
            intervalDomain.integral (fun x => (u τ x) ^ pExp)) t +
        B * intervalDomain.integral (fun x => (u t x) ^ pExp) ≤ D := by
  have hinterp :=
    agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap hsol hboot
  obtain ⟨A, hA, B, hB, K, hK, L, hfull⟩ := henergy pExp hpExp
  let eps : ℝ := A / (2 * K)
  have heps : 0 < eps := by
    dsimp [eps]
    positivity
  obtain ⟨Ceps, hCeps⟩ := hinterp pExp hpExp eps heps
  refine ⟨B, hB, K * Ceps + L, ?_⟩
  intro t ht0 htT
  let G : ℝ := intervalDomain.integral (fun x =>
    (intervalDomain.gradNorm
      (fun y => (u t y) ^ (pExp / 2)) x) ^ 2)
  let Z : ℝ := intervalDomain.integral (fun x => (u t x) ^ (pExp + rho))
  have hfull_t := hfull t ht0 htT
  have hinterp_t : Z ≤ eps * G + Ceps := by
    simpa [Z, G] using hCeps t ht0 htT
  have hG : 0 ≤ G := by
    dsimp [G]
    rw [intervalDomain_moser_gradient_integral_eq_weighted_of_regularity
      (params := params) (T := T) (pExp := pExp)
      (u := u) (v := v) hsol ht0 htT]
    exact mul_nonneg (sq_nonneg _) <|
      intervalDomain_lp_weighted_gradient_dissipation_nonneg_of_regularity
        (pExp := pExp) hsol ht0 htT
  have hscaled : K * Z ≤ K * (eps * G + Ceps) :=
    mul_le_mul_of_nonneg_left hinterp_t hK.le
  have hKe : K * eps = A / 2 := by
    dsimp [eps]
    field_simp [ne_of_gt hK]
  have hscaled' : K * Z ≤ (A / 2) * G + K * Ceps := by
    calc
      K * Z ≤ K * (eps * G + Ceps) := hscaled
      _ = (A / 2) * G + K * Ceps := by
        rw [mul_add, ← mul_assoc, hKe]
  dsimp [G, Z] at hfull_t hscaled' ⊢
  nlinarith
/-- A linear damping inequality bounds one terminal time window.  No initial
trace is needed: the positive anchor slice is a finite classical slice. -/
theorem intervalDomain_lp_power_bounded_on_terminal_window_of_linear_damping
    {params : CM2Params} {T pExp B D : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hp : 1 < pExp) (hB : 0 < B)
    (hdamp : ∀ t, 0 < t → t < T →
      (1 / pExp) *
          deriv (fun τ =>
            intervalDomain.integral (fun x => (u τ x) ^ pExp)) t +
        B * intervalDomain.integral (fun x => (u t x) ^ pExp) ≤ D) :
    LpPowerBoundedOnTerminalWindow intervalDomain pExp T u := by
  let E : ℝ → ℝ := fun s =>
    intervalDomain.integral (fun x => (u s x) ^ pExp)
  let K : ℝ := max 0 (D / B)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact le_max_left _ _
  have hDK : D ≤ B * K := by
    have hdiv : D / B ≤ K := by
      dsimp [K]
      exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hdiv hB.le
    have hcancel : B * (D / B) = D := by
      field_simp [ne_of_gt hB]
    rwa [hcancel] at hmul
  have hEderivAt : ∀ s, 0 < s → s < T →
      HasDerivAt E (deriv E s) s := by
    intro s hs0 hsT
    have hpow := intervalDomainPowerEnergy_hasDerivAt
      (q := pExp) hsol ⟨hs0, hsT⟩
    have hEq : E = fun r => intervalDomainPowerEnergy pExp u r := by
      funext r
      dsimp [E, intervalDomainPowerEnergy]
      exact intervalDomain_integral_rpow_eq_lift_integral
    rw [hEq]
    exact hpow.differentiableAt.hasDerivAt
  have hEcont : ContinuousOn E (Set.Ioo (0 : ℝ) T) := by
    intro s hs
    exact (hEderivAt s hs.1 hs.2).continuousAt.continuousWithinAt
  have hEderiv : ∀ s ∈ Set.Ioo (0 : ℝ) T, K < E s →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt E d s := by
    intro s hs hKs
    have hDamp := hdamp s hs.1 hs.2
    have hp0 : 0 < pExp := lt_trans zero_lt_one hp
    refine ⟨deriv E s, ?_, hEderivAt s hs.1 hs.2⟩
    have hinv : 0 < 1 / pExp := one_div_pos.mpr hp0
    have hBE : B * K < B * E s := mul_lt_mul_of_pos_left hKs hB
    change (1 / pExp) * deriv E s + B * E s ≤ D at hDamp
    nlinarith
  intro anchor hanchor0 hanchorT
  let C : ℝ := max K (E anchor)
  refine ⟨C, ?_⟩
  intro t hat htT
  have hEt : E t ≤ C := by
    by_cases hle : E t ≤ K
    · exact hle.trans (le_max_left _ _)
    · push Not at hle
      by_cases heq : t = anchor
      · subst t
        exact le_max_right _ _
      · have hat_lt : anchor < t :=
          lt_of_le_of_ne hat (Ne.symm heq)
        have habove : ∀ s ∈ Set.Ioc (0 : ℝ) t, K < E s :=
          threshold_persists_below_of_hasDerivAt_nonpos
            (lt_of_lt_of_le hanchor0 hat) htT hEcont hEderiv hle
        have hsubIoo : Set.Icc anchor t ⊆ Set.Ioo (0 : ℝ) T := fun z hz =>
          ⟨lt_of_lt_of_le hanchor0 hz.1, lt_of_le_of_lt hz.2 htT⟩
        have hsubIoc : Set.Ioo anchor t ⊆ Set.Ioc (0 : ℝ) t := fun z hz =>
          ⟨lt_trans hanchor0 hz.1, hz.2.le⟩
        have hanti : AntitoneOn E (Set.Icc anchor t) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (hEcont.mono hsubIoo)
          · intro z hz
            rw [interior_Icc] at hz
            exact ((hEderivAt z
              (lt_trans hanchor0 hz.1) (lt_trans hz.2 htT)).differentiableAt
                ).differentiableWithinAt
          · intro z hz
            rw [interior_Icc] at hz
            have hzIoo : z ∈ Set.Ioo (0 : ℝ) T :=
              ⟨lt_trans hanchor0 hz.1, lt_trans hz.2 htT⟩
            obtain ⟨d, hd, hD⟩ := hEderiv z hzIoo (habove z (hsubIoc hz))
            rw [hD.deriv]
            exact hd
        have hEtEa : E t ≤ E anchor :=
          hanti (Set.left_mem_Icc.mpr hat_lt.le)
            (Set.right_mem_Icc.mpr hat_lt.le) hat_lt.le
        exact hEtEa.trans (le_max_right _ _)
  simpa [E] using hEt
/-- Correct positive-time form of the abstract Lemma 2.6 bootstrap on the
unit interval: every exponent is uniformly bounded on a terminal subwindow.
For exponents below the seed this follows from finite-measure monotonicity;
for exponents above it, Agmon absorption and scalar damping apply directly. -/
theorem intervalDomain_abstractLpBootstrap_terminal
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (params.N : ℝ) T rho p0)
    (henergy : LpBootstrapEnergyInequality intervalDomain u T rho p0) :
    ∀ pExp > 1,
      LpPowerBoundedOnTerminalWindow intervalDomain pExp T u := by
  intro pExp hpExp
  by_cases hp : p0 ≤ pExp
  · obtain ⟨B, hB, D, hdamp⟩ :=
      intervalDomain_bootstrap_linear_damping_of_energy
        hsol hboot henergy hp
    exact intervalDomain_lp_power_bounded_on_terminal_window_of_linear_damping
      hsol hpExp hB hdamp
  · have hp_le : pExp ≤ p0 := le_of_lt (lt_of_not_ge hp)
    have hLp : LpPowerBoundedBefore intervalDomain pExp T u :=
      intervalDomain_LpPowerBoundedBefore_mono_of_integrable_nonneg
        hpExp hp_le
        (fun t ht0 htT x => (hsol.u_pos_prime ht0 htT (x := x)).le)
        (fun t ht0 htT =>
          intervalDomain_u_rpow_intervalIntegrable_of_regularity
            (q := pExp) hsol ht0 htT)
        (fun t ht0 htT =>
          intervalDomain_u_rpow_intervalIntegrable_of_regularity
            (q := p0) hsol ht0 htT)
        (AbstractLpBootstrapHypothesis.initial_lp_bound hboot)
    exact lpPowerBoundedOnTerminalWindow_of_boundedBefore hLp
end Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainLpBootstrapEnergyInequality
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainCorollary21

theorem solution
    (p : CM2Params) :
    Corollary_2_1_TerminalWindow p := by
  intro T hT u v hsol hbootstrap pExp hpExp
  rcases hbootstrap with ⟨rho, hrho, hcross, p0, hp0, hseed⟩
  have hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (p.N : ℝ) T rho p0 :=
    ⟨hrho, hT, hp0, hseed⟩
  exact intervalDomain_abstractLpBootstrap_terminal
    hsol hboot
      (intervalDomain_LpBootstrapEnergyInequality_of_regularity
        hsol hcross hboot)
    pExp hpExp
