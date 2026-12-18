-- Prove2me | solution 1 for StratMisrep.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:40:04.886484+00:00
-- url     : https://prove2.me/submissions/8cd1189b-4efb-4494-9419-32f898669085

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

open StratMisrep
open MeasureTheory

private lemma cdf_eq_intervalIntegral (D : CHMSPricing.SpmMatroid.ValueDist)
    {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    D.cdf θ = ∫ x in D.lo..θ, D.f x := by
  have hle : D.lo ≤ θ := hθ.1
  have hhi : θ ≤ D.hi := hθ.2
  have hmeas : Measurable (fun x => ENNReal.ofReal (D.f x)) :=
    ENNReal.measurable_ofReal.comp D.f_measurable
  have hlaw : D.law (Set.Iic θ) =
      ∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x) := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic θ ∩ Set.Icc D.lo D.hi = Set.Icc D.lo θ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hhi⟩⟩
    rw [hinter]
  have hint_icc : IntegrableOn D.f (Set.Icc D.lo θ) volume := by
    have hI : IntegrableOn D.f (Set.Ioc D.lo θ) volume :=
      (D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.mpr (Or.inl ⟨hle, hhi⟩)))).1
    exact hI.congr_set_ae Ioc_ae_eq_Icc.symm
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo θ)), 0 ≤ D.f x := by
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    exact (D.f_pos x ⟨hx.1, hx.2.trans hhi⟩).le
  have htoReal : (∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x)).toReal =
      ∫ x in Set.Icc D.lo θ, D.f x :=
    (integral_eq_lintegral_of_nonneg_ae hnn hint_icc.aestronglyMeasurable).symm
  rw [CHMSPricing.SpmMatroid.ValueDist.cdf, hlaw, htoReal]
  rw [intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma cdf_nonneg_and_le_one (D : CHMSPricing.SpmMatroid.ValueDist)
    {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    0 ≤ D.cdf θ ∧ D.cdf θ ≤ 1 := by
  rw [cdf_eq_intervalIntegral D hθ]
  have hint1 : IntervalIntegrable D.f volume D.lo θ :=
    D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl hθ)))
  have hint2 : IntervalIntegrable D.f volume θ D.hi :=
    D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl hθ)) Set.right_mem_uIcc)
  have h0 : 0 ≤ ∫ x in D.lo..θ, D.f x := by
    apply intervalIntegral.integral_nonneg hθ.1
    intro x hx
    exact (D.f_pos x ⟨hx.1, hx.2.trans hθ.2⟩).le
  have h1 : 0 ≤ ∫ x in θ..D.hi, D.f x := by
    apply intervalIntegral.integral_nonneg hθ.2
    intro x hx
    exact (D.f_pos x ⟨hθ.1.trans hx.1, hx.2⟩).le
  have hsum := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [D.f_integral] at hsum
  exact ⟨h0, by linarith⟩

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (b1lo b1hi b2 : ℝ) (hA : Assumption1 D b1lo b1hi b2) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n 1) := by
  rcases hA with ⟨hb1lo, hb1hi, hb2, hfA⟩
  have hf_cont : ContinuousOn D.f (Set.Icc D.lo D.hi) := fun θ hθ => by
    rcases hfA θ hθ with ⟨_, _, d, hd, _⟩
    exact hd.continuousWithinAt
  have hcdf_cont : ContinuousOn D.cdf (Set.Icc D.lo D.hi) := by
    have hint_uicc : IntegrableOn D.f (Set.uIcc D.lo D.hi) volume := by
      rw [Set.uIcc_of_le D.lo_lt_hi.le]
      exact D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hcont_prim : ContinuousOn (fun x => ∫ t in D.lo..x, D.f t) (Set.Icc D.lo D.hi) := by
      simpa [Set.uIcc_of_le D.lo_lt_hi.le] using
        intervalIntegral.continuousOn_primitive_interval hint_uicc
    exact hcont_prim.congr (fun θ hθ => cdf_eq_intervalIntegral D hθ)
  have hcdf_deriv : ∀ θ ∈ Set.Ioo D.lo D.hi,
      HasDerivAt D.cdf (D.f θ) θ := by
    intro θ hθ
    have hθ_icc : θ ∈ Set.Icc D.lo D.hi := Set.Ioo_subset_Icc_self hθ
    have hI : HasDerivAt (fun u => ∫ x in D.lo..u, D.f x) (D.f θ) θ := by
      have hint : IntervalIntegrable D.f volume D.lo θ :=
        D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl hθ_icc)))
      have hmeas : StronglyMeasurableAtFilter D.f (nhds θ) volume :=
        D.f_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      have hcont_at : ContinuousAt D.f θ :=
        (hf_cont θ hθ_icc).continuousAt (Icc_mem_nhds hθ.1 hθ.2)
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
    have hev : (fun u => ∫ x in D.lo..u, D.f x) =ᶠ[nhds θ] D.cdf := by
      filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with u hu
      exact (cdf_eq_intervalIntegral D hu).symm
    exact hI.congr_of_eventuallyEq hev.symm
  refine ⟨Nat.ceil (b2 / b1lo ^ 2) + 3, by omega, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := by omega
  let g : ℝ → ℝ := fun θ => ((n - 1 : ℕ) : ℝ) * D.cdf θ ^ (n - 2) * D.f θ
  have hQE_eq : Set.EqOn (QE D n 1) (fun θ => D.cdf θ ^ (n - 1)) (Set.Icc D.lo D.hi) := by
    intro θ _
    simp [QE]
  have hQE_deriv : ∀ θ ∈ Set.Ioo D.lo D.hi, HasDerivAt (QE D n 1) (g θ) θ := by
    intro θ hθ
    have hp : HasDerivAt (fun x => D.cdf x ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * D.cdf θ ^ (n - 1 - 1) * D.f θ) θ :=
      (hcdf_deriv θ hθ).pow (n - 1)
    have hpow_eq : n - 1 - 1 = n - 2 := by omega
    rw [hpow_eq] at hp
    have hev : QE D n 1 =ᶠ[nhds θ] fun x => D.cdf x ^ (n - 1) := by
      filter_upwards [Icc_mem_nhds hθ.1 hθ.2] with u hu
      exact hQE_eq hu
    exact hp.congr_of_eventuallyEq hev
  have hg_cont : ContinuousOn g (Set.Icc D.lo D.hi) := by
    exact ((continuousOn_const.mul (hcdf_cont.pow (n - 2))).mul hf_cont)
  have hg_mono : MonotoneOn g (Set.Icc D.lo D.hi) := by
    have hbound : b2 ≤ ((n - 2 : ℕ) : ℝ) * b1lo ^ 2 := by
      have hceil : b2 / b1lo ^ 2 ≤ (Nat.ceil (b2 / b1lo ^ 2) : ℝ) := Nat.le_ceil _
      have hn_le : (Nat.ceil (b2 / b1lo ^ 2) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (b2 / b1lo ^ 2) ≤ n - 2)
      have hb1sq : 0 < b1lo ^ 2 := sq_pos_of_pos hb1lo
      calc b2 = (b2 / b1lo ^ 2) * b1lo ^ 2 := by field_simp
        _ ≤ (Nat.ceil (b2 / b1lo ^ 2) : ℝ) * b1lo ^ 2 := by gcongr
        _ ≤ ((n - 2 : ℕ) : ℝ) * b1lo ^ 2 := by gcongr
    refine monotoneOn_of_deriv_nonneg (convex_Icc D.lo D.hi) hg_cont ?_ ?_
    · intro θ hθ
      rw [interior_Icc] at hθ
      have hθ_icc : θ ∈ Set.Icc D.lo D.hi := Set.Ioo_subset_Icc_self hθ
      rcases hfA θ hθ_icc with ⟨_, _, d, hd, _⟩
      have hd_at : HasDerivAt D.f d θ := hd.hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
      have hpow : HasDerivAt (fun x => D.cdf x ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * D.cdf θ ^ (n - 2 - 1) * D.f θ) θ :=
        (hcdf_deriv θ hθ).pow (n - 2)
      have hmul := (hpow.const_mul ((n - 1 : ℕ) : ℝ)).mul hd_at
      exact hmul.differentiableAt.differentiableWithinAt
    · intro θ hθ
      rw [interior_Icc] at hθ
      have hθ_icc : θ ∈ Set.Icc D.lo D.hi := Set.Ioo_subset_Icc_self hθ
      rcases hfA θ hθ_icc with ⟨hflo, _, d, hd, hdb⟩
      rcases cdf_nonneg_and_le_one D hθ_icc with ⟨hF0, hF1⟩
      have hd_at : HasDerivAt D.f d θ := hd.hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
      have hpow : HasDerivAt (fun x => D.cdf x ^ (n - 2))
          (((n - 2 : ℕ) : ℝ) * D.cdf θ ^ (n - 2 - 1) * D.f θ) θ :=
        (hcdf_deriv θ hθ).pow (n - 2)
      have hmul : HasDerivAt g
          (((n - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * D.cdf θ ^ (n - 2 - 1) * D.f θ) * D.f θ +
            ((n - 1 : ℕ) : ℝ) * D.cdf θ ^ (n - 2) * d) θ :=
        (hpow.const_mul ((n - 1 : ℕ) : ℝ)).mul hd_at
      rw [hmul.deriv]
      have hn2_eq : n - 2 = (n - 3) + 1 := by omega
      have hn21 : n - 2 - 1 = n - 3 := by omega
      have hexpr :
          ((n - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * D.cdf θ ^ (n - 2 - 1) * D.f θ) * D.f θ +
            ((n - 1 : ℕ) : ℝ) * D.cdf θ ^ (n - 2) * d =
          ((n - 1 : ℕ) : ℝ) * D.cdf θ ^ (n - 3) *
            (((n - 2 : ℕ) : ℝ) * D.f θ ^ 2 + D.cdf θ * d) := by
        rw [hn21, hn2_eq, pow_succ]
        ring
      rw [hexpr]
      have hinner : 0 ≤ ((n - 2 : ℕ) : ℝ) * D.f θ ^ 2 + D.cdf θ * d := by
        have hfsq : b1lo ^ 2 ≤ D.f θ ^ 2 := by nlinarith
        have hd_bound : -b2 ≤ D.cdf θ * d := by
          calc -b2 = 1 * (-b2) := by ring
            _ ≤ D.cdf θ * (-b2) := by nlinarith
            _ ≤ D.cdf θ * d := by gcongr
        have hn2_nn : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      positivity
  have hQE_cont : ContinuousOn (QE D n 1) (Set.Icc D.lo D.hi) :=
    (hcdf_cont.pow (n - 1)).congr (fun θ hθ => hQE_eq hθ)
  have hQE_diff : DifferentiableOn ℝ (QE D n 1) (interior (Set.Icc D.lo D.hi)) := by
    intro θ hθ
    rw [interior_Icc] at hθ
    exact (hQE_deriv θ hθ).differentiableAt.differentiableWithinAt
  have hderiv_mono : MonotoneOn (deriv (QE D n 1)) (interior (Set.Icc D.lo D.hi)) := by
    have hderiv_eq : ∀ θ ∈ interior (Set.Icc D.lo D.hi), deriv (QE D n 1) θ = g θ := by
      intro θ hθ
      rw [interior_Icc] at hθ
      exact (hQE_deriv θ hθ).deriv
    intro x hx y hy hxy
    rw [hderiv_eq x hx, hderiv_eq y hy]
    exact hg_mono (interior_subset hx) (interior_subset hy) hxy
  exact hderiv_mono.convexOn_of_deriv (convex_Icc D.lo D.hi) hQE_cont hQE_diff
