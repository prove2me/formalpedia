-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainMChiNonpos.lemma31_above_capacity_M
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:59.668184+00:00
-- url     : https://prove2.me/submissions/c3122c1d-307d-4647-866b-75d19f7b82f6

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
import Theorems.hex_0d.hex_a1.Thm_Chemotaxis_MaxPrincipleAtoms_sliceMax_dini_of_argmax_bound
import Theorems.hex_7c.hex_ae.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_left_M
import Theorems.hex_0c.hex_4a.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_boundary_max_point_right_M
import Theorems.hex_3b.hex_8d.Thm_Chemotaxis_Paper2_IntervalDomainMChiNonpos_interior_max_point_of_solution_M

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.MinPersistenceAtoms
/-- The spatial maximum is attained and bounds slices from above. -/
theorem sliceMax_isMaxOn {F : ℝ → ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (0:ℝ) 1,
      F t x = sSup (F t '' Set.Icc (0:ℝ) 1) := by
  have hslice : ContinuousOn (F t) (Set.Icc (0:ℝ) 1) := by
    intro x hx
    exact ((hF (t, x) ⟨ht, hx⟩).comp
      (Continuous.continuousWithinAt (by fun_prop))
      (fun y hy => ⟨ht, hy⟩) : ContinuousWithinAt (fun y => F t y) _ x)
  have himg : IsCompact (F t '' Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hslice
  have hne : (F t '' Set.Icc (0:ℝ) 1).Nonempty :=
    ⟨F t 0, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨x, hx, hxeq⟩ := himg.sSup_mem hne
  exact ⟨x, hx, hxeq⟩
/-- **Continuity of the maximum trajectory** on a compact slab. -/
theorem sliceMax_continuousOn {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => sSup (F t '' Set.Icc (0:ℝ) 1))
      (Set.Icc a b) := by
  have hcpt : IsCompact (Set.Icc a b ×ˢ Set.Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcpt.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro s hs hst
  have hkey : ∀ r r' : ℝ, r ∈ Set.Icc a b → r' ∈ Set.Icc a b →
      dist r r' < δ →
      sSup (F r' '' Set.Icc (0:ℝ) 1)
        ≤ sSup (F r '' Set.Icc (0:ℝ) 1) + ε / 2 := by
    intro r r' hr hr' hrr'
    obtain ⟨x', hx', hx'eq⟩ := sliceMax_isMaxOn hr' hF
    have hbdd : BddAbove (F r '' Set.Icc (0:ℝ) 1) := by
      have hslice : ContinuousOn (F r) (Set.Icc (0:ℝ) 1) := by
        intro x hx
        exact ((hF (r, x) ⟨hr, hx⟩).comp
          (Continuous.continuousWithinAt (by fun_prop))
          (fun y hy => ⟨hr, hy⟩) :
            ContinuousWithinAt (fun y => F r y) _ x)
      exact (isCompact_Icc.image_of_continuousOn hslice).bddAbove
    have hmem : F r x' ∈ F r '' Set.Icc (0:ℝ) 1 :=
      Set.mem_image_of_mem _ hx'
    have h1 : F r x' ≤ sSup (F r '' Set.Icc (0:ℝ) 1) := le_csSup hbdd hmem
    have h2 : dist (F r' x') (F r x') < ε / 2 := by
      have := hmod (r', x') ⟨hr', hx'⟩ (r, x') ⟨hr, hx'⟩ ?_
      · simpa [Function.uncurry] using this
      · rw [Prod.dist_eq]
        simp only [dist_self]
        rw [max_eq_left dist_nonneg, dist_comm]
        exact hrr'
    rw [Real.dist_eq] at h2
    have h3 : F r' x' ≤ F r x' + ε / 2 := by
      have := (abs_lt.mp h2).2
      linarith
    rw [← hx'eq]
    linarith
  have hfwd := hkey t s ht hs (by rwa [dist_comm])
  have hbwd := hkey s t hs ht hst
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith
end Chemotaxis.MinPersistenceAtoms
end
end

section
open Set Filter Topology
noncomputable section
namespace Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.IntervalDomain
/-- For a nonnegative profile the abstract sup-norm equals the spatial `sSup`
of the lift over `[0,1]`. -/
theorem supNorm_eq_sSup_lift_image {f : intervalDomainPoint → ℝ}
    (hf : ∀ p, 0 ≤ f p) :
    intervalDomainSupNorm f
      = sSup ((fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1) := by
  have hset : Set.range (fun x : intervalDomainPoint => |f x|)
      = (fun x => intervalDomainLift f x) '' Set.Icc (0:ℝ) 1 := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, by simp [intervalDomainLift, abs_of_nonneg (hf q)]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, by simp [intervalDomainLift, hx, abs_of_nonneg (hf ⟨x, hx⟩)]⟩
  rw [intervalDomainSupNorm, hset]
end Chemotaxis.MaxPrincipleAtoms
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Chemotaxis.MaxPrincipleAtoms
open Chemotaxis.MinPersistenceAtoms
open Set Filter Topology
noncomputable section
namespace Chemotaxis.Paper2.Lemma31Closure
/-- **Monotonicity from a one-sided Dini condition on a window `[α,β]`.**  The
general-interval form of `supNorm_nonincreasing_of_dini`, via the same Grönwall
reduction (`le_gronwallBound_of_liminf_deriv_right_le`). -/
theorem mono_of_dini_window {M : ℝ → ℝ} {α β : ℝ}
    (hcont : ContinuousOn M (Set.Icc α β))
    (hDini : ∀ x ∈ Set.Ico α β, ∀ r : ℝ, 0 < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x), (z - x)⁻¹ * (M z - M x) < r)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Set.Icc α β) (h₂ : t₂ ∈ Set.Icc α β) (hle : t₁ ≤ t₂) :
    M t₂ ≤ M t₁ := by
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc α β := fun s hs =>
    ⟨le_trans h₁.1 hs.1, le_trans hs.2 h₂.2⟩
  have hcont' : ContinuousOn M (Set.Icc t₁ t₂) := hcont.mono hsub
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := M) (f' := fun _ => 0) (δ := M t₁) (K := 0) (ε := 0) (a := t₁) (b := t₂)
    hcont'
    (by
      intro x hx r hr
      exact hDini x ⟨le_trans h₁.1 hx.1, lt_of_lt_of_le hx.2 h₂.2⟩ r hr)
    (le_refl _) (by intro x _; simp)
  have hbx := hgron t₂ (Set.right_mem_Icc.mpr hle)
  rwa [gronwallBound_ε0, zero_mul, Real.exp_zero, mul_one] at hbx
end Chemotaxis.Paper2.Lemma31Closure
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Chemotaxis.MinPersistenceAtoms
open Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMChiNonpos
/-- Reaction-only slope bound at every spatial maximum. -/
theorem max_point_slope_bound_M
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x ≤
      intervalDomainLift (u t) x.1 *
        (p.a - p.b * intervalDomainLift (u t) x.1 ^ p.α) := by
  rcases lt_or_eq_of_le x.2.1 with h0 | h0
  · rcases lt_or_eq_of_le x.2.2 with h1 | h1
    · exact interior_max_point_of_solution_M hχ hsol ht0 htT
        ⟨h0, h1⟩ hmax
    · have hx11 : x.1 = 1 := h1
      have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
          intervalDomainLift (u t) 1 := by
        intro y
        have hlift1 : intervalDomainLift (u t) 1 = u t x := by
          rw [intervalDomainLift, dif_pos
            (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
              ⟨zero_le_one, le_rfl⟩)]
          exact congrArg (u t) (Subtype.ext hx11.symm)
        rw [hlift1]
        unfold intervalDomainLift
        split_ifs with hy
        · exact hmax ⟨y, hy⟩
        · exact (hsol.u_pos_prime ht0 htT (x := x)).le
      have hb := boundary_max_point_right_M hχ hsol ht0 htT hmaxlift
      have htd : intervalDomain.timeDeriv u t x =
          deriv (fun r => intervalDomainLift (u r) 1) t := by
        change deriv (fun s => u s x) t =
          deriv (fun r => intervalDomainLift (u r) 1) t
        congr 1
        funext r
        rw [intervalDomainLift, dif_pos
          (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
            ⟨zero_le_one, le_rfl⟩)]
        exact (congrArg (u r) (Subtype.ext hx11.symm)).symm
      rw [hx11, htd]
      exact hb
  · have hx10 : x.1 = 0 := h0.symm
    have hmaxlift : ∀ y, intervalDomainLift (u t) y ≤
        intervalDomainLift (u t) 0 := by
      intro y
      have hlift0 : intervalDomainLift (u t) 0 = u t x := by
        rw [intervalDomainLift, dif_pos
          (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
            ⟨le_rfl, zero_le_one⟩)]
        exact congrArg (u t) (Subtype.ext hx10.symm)
      rw [hlift0]
      unfold intervalDomainLift
      split_ifs with hy
      · exact hmax ⟨y, hy⟩
      · exact (hsol.u_pos_prime ht0 htT (x := x)).le
    have hb := boundary_max_point_left_M hχ hsol ht0 htT hmaxlift
    have htd : intervalDomain.timeDeriv u t x =
        deriv (fun r => intervalDomainLift (u r) 0) t := by
      change deriv (fun s => u s x) t =
        deriv (fun r => intervalDomainLift (u r) 0) t
      congr 1
      funext r
      rw [intervalDomainLift, dif_pos
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
          ⟨le_rfl, zero_le_one⟩)]
      exact (congrArg (u r) (Subtype.ext hx10.symm)).symm
    rw [hx10, htd]
    exact hb
end Chemotaxis.Paper2.IntervalDomainMChiNonpos
end
end

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis.MaxPrincipleAtoms Set
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMChiNonpos

theorem solution
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {T : ℝ} (_hT : 0 < T) {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t₀ : ℝ} (_ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    (hsup : (p.a / p.b) ^ (1 / p.α) < intervalDomainM.supNorm (u t₀)) :
    SupNormNonincreasingOn intervalDomainM u (Set.Ioc (0 : ℝ) t₀) := by
  obtain ⟨_, hTimeReg, _, _, hClosed, hdF6, hSol7⟩ := hsol.regularity
  set M : ℝ → ℝ := fun t => intervalDomainM.supNorm (u t) with hM_def
  set c : ℝ := (p.a / p.b) ^ (1 / p.α) with hc_def
  have hMt₀ : c < M t₀ := hsup
  have hca : (0 : ℝ) ≤ p.a / p.b := div_nonneg ha.le hb.le
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hca _
  have hcpow : c ^ p.α = p.a / p.b := by
    rw [hc_def, ← Real.rpow_mul hca,
      one_div_mul_cancel (ne_of_gt p.hα), Real.rpow_one]
  have hcap : ∀ m : ℝ, 0 ≤ m → c ≤ m →
      p.a - p.b * m ^ p.α ≤ 0 := by
    intro m hm hcm
    have h1 : c ^ p.α ≤ m ^ p.α :=
      Real.rpow_le_rpow hc_nonneg hcm p.hα.le
    rw [hcpow] at h1
    have h2 := (div_le_iff₀ hb).mp h1
    nlinarith [h2]
  have hsupeq : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      M s = sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
    fun s hs => supNorm_eq_sSup_lift_image
      (fun q => (hsol.u_pos_prime hs.1 hs.2).le)
  have hFwin : ∀ {a b : ℝ}, Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T →
      ContinuousOn
        (Function.uncurry (fun t y => intervalDomainLift (u t) y))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun hsub => hSol7.1.mono (Set.prod_mono hsub (le_refl _))
  have hMcont : ContinuousOn M (Set.Ioo (0 : ℝ) T) := by
    have hSSup : ContinuousOn
        (fun t => sSup
          (intervalDomainLift (u t) '' Set.Icc (0 : ℝ) 1))
        (Set.Ioo (0 : ℝ) T) := by
      intro x hx
      have ha_pos : 0 < x / 2 := by linarith [hx.1]
      have hb_T : (x + T) / 2 < T := by linarith [hx.2]
      have hax : x / 2 < x := by linarith [hx.1]
      have hxb : x < (x + T) / 2 := by linarith [hx.2]
      have hsub : Set.Icc (x / 2) ((x + T) / 2) ⊆
          Set.Ioo (0 : ℝ) T := fun s hs =>
        ⟨lt_of_lt_of_le ha_pos hs.1, lt_of_le_of_lt hs.2 hb_T⟩
      exact ((sliceMax_continuousOn (hFwin hsub)) x
        ⟨hax.le, hxb.le⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hax hxb))
    exact hSSup.congr hsupeq
  have hmono_win : ∀ a b : ℝ,
      Set.Icc a b ⊆ Set.Ioo (0 : ℝ) T →
      (∀ s ∈ Set.Icc a b, c ≤ M s) →
      ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ ≤ t₂ →
        M t₂ ≤ M t₁ := by
    intro a b hab hge
    have hFab := hFwin hab
    have hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ContinuousOn (fun r => intervalDomainLift (u r) y)
          (Set.Icc a b) := by
      intro y hy
      have hmaps : Set.MapsTo (fun r => (r, y)) (Set.Icc a b)
          (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
        fun w hw => ⟨hw, hy⟩
      exact hFab.comp (Continuous.continuousOn (by fun_prop)) hmaps
    have hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ∀ s ∈ Set.Ioo a b,
          HasDerivAt (fun r => intervalDomainLift (u r) y)
            (deriv (fun r => intervalDomainLift (u r) y) s) s := by
      intro y hy s hs
      have hsInt : s ∈ Set.Ioo (0 : ℝ) T :=
        hab (Set.Ioo_subset_Icc_self hs)
      have hfun : (fun r => intervalDomainLift (u r) y) =
          fun r => u r ⟨y, hy⟩ := by
        funext r
        rw [intervalDomainLift, dif_pos hy]
      rw [hfun]
      exact ((hTimeReg ⟨y, hy⟩ s hsInt).1.1).hasDerivAt
    have hdFc : ContinuousOn
        (Function.uncurry
          (fun s y => deriv (fun r => intervalDomainLift (u r) y) s))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
      hdF6.1.mono (Set.prod_mono hab (le_refl _))
    have hsupeq_ab : ∀ s ∈ Set.Icc a b,
        M s = sSup
          (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
      fun s hs => hsupeq s (hab hs)
    have hbnd : ∀ s ∈ Set.Icc a b,
        ∀ xs ∈ Set.Icc (0 : ℝ) 1,
          intervalDomainLift (u s) xs =
              sSup (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) →
            deriv (fun r => intervalDomainLift (u r) xs) s ≤
              (0 : ℝ) * sSup
                (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) := by
      intro s hs xs hxs hargmax
      rw [zero_mul]
      have hsmem := hab hs
      have hmax : ∀ y, u s y ≤ u s ⟨xs, hxs⟩ := by
        intro y
        have hcontU : ContinuousOn (intervalDomainLift (u s))
            (Set.Icc (0 : ℝ) 1) :=
          (hClosed s hsmem).1.1.continuousOn
        have hbdd : BddAbove
            (intervalDomainLift (u s) '' Set.Icc (0 : ℝ) 1) :=
          (isCompact_Icc.image_of_continuousOn hcontU).bddAbove
        have huy : u s y = intervalDomainLift (u s) y.1 := by
          rw [intervalDomainLift,
            dif_pos (show (y.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from y.2)]
        have huq : u s ⟨xs, hxs⟩ = intervalDomainLift (u s) xs := by
          rw [intervalDomainLift, dif_pos hxs]
        rw [huy, huq, hargmax]
        exact le_csSup hbdd (Set.mem_image_of_mem _ y.2)
      have hsl := max_point_slope_bound_M hχ hsol
        hsmem.1 hsmem.2 hmax
      have htd : intervalDomain.timeDeriv u s ⟨xs, hxs⟩ =
          deriv (fun r => intervalDomainLift (u r) xs) s := by
        change deriv (fun r => u r ⟨xs, hxs⟩) s =
          deriv (fun r => intervalDomainLift (u r) xs) s
        congr 1
        funext r
        rw [intervalDomainLift, dif_pos hxs]
      rw [htd] at hsl
      have hxs_eq : intervalDomainLift (u s) xs = M s := by
        rw [hsupeq_ab s hs, hargmax]
      have hxs_nonneg : 0 ≤ intervalDomainLift (u s) xs := by
        rw [intervalDomainLift, dif_pos hxs]
        exact (hsol.u_pos_prime hsmem.1 hsmem.2).le
      have hcap_s : p.a -
          p.b * intervalDomainLift (u s) xs ^ p.α ≤ 0 :=
        hcap _ hxs_nonneg (by rw [hxs_eq]; exact hge s hs)
      exact le_trans hsl
        (mul_nonpos_of_nonneg_of_nonpos hxs_nonneg hcap_s)
    have hDini : ∀ x ∈ Set.Ico a b, ∀ r : ℝ, 0 < r →
        ∃ᶠ z in nhdsWithin x (Set.Ioi x),
          (z - x)⁻¹ * (M z - M x) < r := by
      intro x hx r hr
      have hdini := sliceMax_dini_of_argmax_bound (Kp := 0) hFab
        hslice_cont hslice_diff (sliceMax_continuousOn hFab) hdFc hbnd
          x hx r (by rw [zero_mul]; exact hr)
      have hev : ∀ᶠ z in nhdsWithin x (Set.Ioi x), z ∈ Set.Icc a b := by
        have hmem : Set.Ioo x b ∈ nhdsWithin x (Set.Ioi x) := by
          rw [← Set.Ioi_inter_Iio]
          exact inter_mem_nhdsWithin _ (Iio_mem_nhds hx.2)
        filter_upwards [hmem] with z hz
        exact ⟨le_trans hx.1 hz.1.le, hz.2.le⟩
      refine (hdini.and_eventually hev).mono ?_
      rintro z ⟨hzlt, hzmem⟩
      rw [← hsupeq_ab z hzmem,
        ← hsupeq_ab x (Set.Ico_subset_Icc_self hx)] at hzlt
      exact hzlt
    have hcontM : ContinuousOn M (Set.Icc a b) :=
      (sliceMax_continuousOn hFab).congr hsupeq_ab
    exact fun t₁ h₁ t₂ h₂ hle =>
      Chemotaxis.Paper2.Lemma31Closure.mono_of_dini_window
        hcontM hDini h₁ h₂ hle
  have hpersist : ∀ s ∈ Set.Ioc (0 : ℝ) t₀, c ≤ M s := by
    intro s hsmem
    by_contra hlt
    push Not at hlt
    have hs_pos : 0 < s := hsmem.1
    have hst₀ : s ≤ t₀ := hsmem.2
    have hsub_st₀ : Set.Icc s t₀ ⊆ Set.Ioo (0 : ℝ) T :=
      fun z hz =>
        ⟨lt_of_lt_of_le hs_pos hz.1, lt_of_le_of_lt hz.2 ht₀T⟩
    have hMcont_st₀ : ContinuousOn M (Set.Icc s t₀) :=
      hMcont.mono hsub_st₀
    set A : Set ℝ := {z | z ∈ Set.Icc s t₀ ∧ M z ≤ c} with hA_def
    have hsA : s ∈ A := ⟨⟨le_rfl, hst₀⟩, hlt.le⟩
    have hAbdd : BddAbove A := ⟨t₀, fun z hz => hz.1.2⟩
    have hAne : A.Nonempty := ⟨s, hsA⟩
    have hAeq : A = Set.Icc s t₀ ∩ M ⁻¹' Set.Iic c := by
      ext z
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
    have hAclosed : IsClosed A := by
      rw [hAeq]
      exact hMcont_st₀.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    set tstar : ℝ := sSup A with htstar_def
    have htstar_A : tstar ∈ A := hAclosed.csSup_mem hAne hAbdd
    have htstar_mem : tstar ∈ Set.Icc s t₀ := htstar_A.1
    have hMtstar_le : M tstar ≤ c := htstar_A.2
    have hs_le_tstar : s ≤ tstar := htstar_mem.1
    have htstar_le : tstar ≤ t₀ := htstar_mem.2
    have htstar_lt : tstar < t₀ := by
      rcases lt_or_eq_of_le htstar_le with h | h
      · exact h
      · exfalso
        rw [h] at hMtstar_le
        linarith [hMt₀]
    have hMt₀_le : ∀ z ∈ Set.Ioo tstar t₀, M t₀ ≤ M z := by
      intro z hz
      have hz_pos : 0 < z :=
        lt_of_lt_of_le hs_pos
          (le_trans hs_le_tstar hz.1.le)
      have hzt₀ : Set.Icc z t₀ ⊆ Set.Ioo (0 : ℝ) T :=
        fun r hr =>
          ⟨lt_of_lt_of_le hz_pos hr.1, lt_of_le_of_lt hr.2 ht₀T⟩
      have hge_z : ∀ r ∈ Set.Icc z t₀, c ≤ M r := by
        intro r hr
        by_contra hrlt
        push Not at hrlt
        have hrA : r ∈ A :=
          ⟨⟨le_trans hs_le_tstar (le_trans hz.1.le hr.1), hr.2⟩,
            hrlt.le⟩
        have : r ≤ tstar := le_csSup hAbdd hrA
        exact (not_le.mpr (lt_of_lt_of_le hz.1 hr.1)) this
      exact hmono_win z t₀ hzt₀ hge_z z
        ⟨le_rfl, hz.2.le⟩ t₀ ⟨hz.2.le, le_rfl⟩ hz.2.le
    have hMt₀_le_tstar : M t₀ ≤ M tstar := by
      have : (nhdsWithin tstar (Set.Ioo tstar t₀)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo (ne_of_lt htstar_lt)]
          exact ⟨le_rfl, htstar_lt.le⟩)
      have hcont_r : Tendsto M
          (nhdsWithin tstar (Set.Ioo tstar t₀)) (nhds (M tstar)) :=
        (hMcont_st₀ tstar htstar_mem).mono_left
          (nhdsWithin_mono tstar (fun r hr =>
            ⟨le_of_lt (lt_of_le_of_lt hs_le_tstar hr.1), hr.2.le⟩))
      refine ge_of_tendsto hcont_r ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hMt₀_le z hz
    linarith [hMt₀_le_tstar, hMtstar_le, hMt₀]
  intro t₁ ht₁ t₂ ht₂ hle
  have hsub_t : Set.Icc t₁ t₂ ⊆ Set.Ioo (0 : ℝ) T :=
    fun r hr =>
      ⟨lt_of_lt_of_le ht₁.1 hr.1,
        lt_of_le_of_lt (le_trans hr.2 ht₂.2) ht₀T⟩
  have hge_t : ∀ r ∈ Set.Icc t₁ t₂, c ≤ M r :=
    fun r hr => hpersist r
      ⟨lt_of_lt_of_le ht₁.1 hr.1, le_trans hr.2 ht₂.2⟩
  exact hmono_win t₁ t₂ hsub_t hge_t t₁ ⟨le_rfl, hle⟩
    t₂ ⟨hle, le_rfl⟩ hle
