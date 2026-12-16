-- Prove2me | solution 1 for Chemotaxis.Paper2.parametricSpatialDeriv_timeSlice_continuousOn_interior
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:46:05.367119+00:00
-- url     : https://prove2.me/submissions/4949985f-3e11-4738-a5cd-1ea2626b21ae

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

open Set Topology
open scoped Topology

theorem solution
    {f : ℝ → ℝ → ℝ} {I : Set ℝ} {K theta x : ℝ}
    (hK : 0 ≤ K) (htheta : 0 < theta)
    (hjoint : ContinuousOn (Function.uncurry f)
      (I ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_diff : ∀ t ∈ I,
      DifferentiableOn ℝ (f t) (Set.Ioo (0 : ℝ) 1))
    (hholder : ∀ t ∈ I, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (f t) z - deriv (f t) w| ≤ K * |z - w| ^ theta)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ deriv (f t) x) I := by
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hvalue_cont : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun t ↦ f t z) I := by
    intro z hz
    have hpair : ContinuousOn (fun t : ℝ ↦ ((t, z) : ℝ × ℝ)) I :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun t : ℝ ↦ ((t, z) : ℝ × ℝ)) I
        (I ×ˢ Set.Icc (0 : ℝ) 1) := by
      intro t ht
      exact Set.mem_prod.mpr ⟨ht, hz⟩
    have hcomp := hjoint.comp hpair hmaps
    simpa [Function.comp_def, Function.uncurry] using hcomp
  have hslice_cont : ∀ t ∈ I,
      ContinuousOn (f t) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hpair : ContinuousOn (fun z : ℝ ↦ ((t, z) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hmaps : MapsTo (fun z : ℝ ↦ ((t, z) : ℝ × ℝ))
        (Set.Icc (0 : ℝ) 1) (I ×ˢ Set.Icc (0 : ℝ) 1) := by
      intro z hz
      exact Set.mem_prod.mpr ⟨ht, hz⟩
    have hcomp := hjoint.comp hpair hmaps
    simpa [Function.comp_def, Function.uncurry] using hcomp
  rw [Metric.continuousOn_iff]
  intro q hq eps heps
  have heps3 : 0 < eps / 3 := by linarith
  let modulus : ℝ → ℝ := fun s ↦ K * |s| ^ theta
  have hmodulus_cont : Continuous modulus := by
    dsimp [modulus]
    have habs_cont : Continuous (fun s : ℝ ↦ |s|) := continuous_abs
    exact continuous_const.mul
      (habs_cont.rpow_const (fun _ ↦ Or.inr htheta.le))
  have hmodulus_zero : modulus 0 = 0 := by
    simp [modulus, htheta.ne']
  have hmodulus_at : ContinuousAt modulus 0 := hmodulus_cont.continuousAt
  rw [Metric.continuousAt_iff] at hmodulus_at
  obtain ⟨delta_x, hdelta_x, hmodulus_delta⟩ :=
    hmodulus_at (eps / 3) heps3
  let step : ℝ := min (delta_x / 2) ((1 - x) / 2)
  have hstep_pos : 0 < step := by
    dsimp [step]
    exact lt_min (half_pos hdelta_x) (half_pos (sub_pos.mpr hx.2))
  have hstep_lt_delta : step < delta_x := by
    calc
      step ≤ delta_x / 2 := min_le_left _ _
      _ < delta_x := half_lt_self hdelta_x
  have hstep_lt_boundary : x + step < 1 := by
    have hs : step ≤ (1 - x) / 2 := min_le_right _ _
    linarith [sub_pos.mpr hx.2]
  have hstep_dist : dist step 0 < delta_x := by
    simpa [Real.dist_eq, abs_of_pos hstep_pos] using hstep_lt_delta
  have hmodulus_step_dist := hmodulus_delta hstep_dist
  have hmodulus_step_nonneg : 0 ≤ modulus step := by
    exact mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  have hmodulus_step : modulus step < eps / 3 := by
    rw [hmodulus_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg hmodulus_step_nonneg] at hmodulus_step_dist
    exact hmodulus_step_dist
  let y : ℝ := x + step
  have hxy : x < y := by
    dsimp [y]
    linarith
  have hy1 : y < 1 := by
    simpa [y] using hstep_lt_boundary
  have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans hx.1.le hxy.le, hy1.le⟩
  let secant : ℝ → ℝ := fun t ↦ (f t y - f t x) / (y - x)
  have hsecant_cont : ContinuousOn secant I := by
    dsimp [secant]
    exact ((hvalue_cont y hyIcc).sub (hvalue_cont x hxIcc)).div_const (y - x)
  have happrox : ∀ t ∈ I,
      |deriv (f t) x - secant t| < eps / 3 := by
    intro t ht
    have hIcc_sub : Set.Icc x y ⊆ Set.Icc (0 : ℝ) 1 := by
      intro z hz
      exact ⟨le_trans hx.1.le hz.1, le_trans hz.2 hyIcc.2⟩
    have hIoo_sub : Set.Ioo x y ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro z hz
      exact ⟨hx.1.trans hz.1, lt_of_lt_of_le hz.2 hyIcc.2⟩
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (f t) hxy
      ((hslice_cont t ht).mono hIcc_sub)
      ((hslice_diff t ht).mono hIoo_sub)
    have hcIoo : c ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hx.1.trans hc.1, hc.2.trans hy1⟩
    have hxc : |x - c| ≤ step := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
      exact (sub_le_iff_le_add).2 (by simpa [y, add_comm] using hc.2.le)
    have hrpow : |x - c| ^ theta ≤ step ^ theta := by
      exact Real.rpow_le_rpow (abs_nonneg _) hxc htheta.le
    have hholder_xc := hholder t ht x hx c hcIoo
    have hbound : K * |x - c| ^ theta < eps / 3 := by
      calc
        K * |x - c| ^ theta ≤ K * step ^ theta :=
          mul_le_mul_of_nonneg_left hrpow hK
        _ = modulus step := by simp [modulus, abs_of_pos hstep_pos]
        _ < eps / 3 := hmodulus_step
    have hc_secant : deriv (f t) c = secant t := by
      simpa [secant] using hc_eq
    rw [← hc_secant]
    exact lt_of_le_of_lt hholder_xc hbound
  rw [Metric.continuousOn_iff] at hsecant_cont
  obtain ⟨delta_t, hdelta_t, hsecant_delta⟩ :=
    hsecant_cont q hq (eps / 3) heps3
  refine ⟨delta_t, hdelta_t, ?_⟩
  intro t ht hdist
  have hsecant_close : |secant t - secant q| < eps / 3 := by
    simpa [Real.dist_eq] using hsecant_delta t ht hdist
  have happrox_t := happrox t ht
  have happrox_q : |secant q - deriv (f q) x| < eps / 3 := by
    simpa [abs_sub_comm] using happrox q hq
  rw [Real.dist_eq]
  calc
    |deriv (f t) x - deriv (f q) x|
        = |(deriv (f t) x - secant t) +
            (secant t - secant q) +
            (secant q - deriv (f q) x)| := by ring_nf
    _ ≤ |deriv (f t) x - secant t| +
          |secant t - secant q| +
          |secant q - deriv (f q) x| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)
    _ < eps / 3 + eps / 3 + eps / 3 := by
        exact add_lt_add (add_lt_add happrox_t hsecant_close) happrox_q
    _ = eps := by ring
