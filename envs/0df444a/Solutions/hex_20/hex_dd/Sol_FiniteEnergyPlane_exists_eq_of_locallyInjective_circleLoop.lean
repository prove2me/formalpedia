-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eq_of_locallyInjective_circleLoop
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T20:29:26.597472+00:00
-- url     : https://prove2.me/submissions/7ebc24d2-63eb-4141-9c82-bc4027ee9f7f

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib



/-! Child S of P fb9b3dbb: a locally injective loop on the unit circle is onto. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology

theorem gbps_eq_neg_one {z : ℂ} (hz : ‖z‖ = 1) (h : z ∉ Complex.slitPlane) : z = -1 := by
  rw [Complex.mem_slitPlane_iff] at h
  push_neg at h
  obtain ⟨hre, him⟩ := h
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  rw [him, mul_zero, add_zero] at h2
  have : z.re = -1 := by nlinarith
  exact Complex.ext (by simp [this]) (by simp [him])

theorem surjOn_sphere_of_locallyInjective_loop_aux (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (h1 : ∀ t, ‖γ t‖ = 1)
    (hloc : ∀ t, ∃ ε > 0, InjOn γ (ball t ε)) (y : ℂ) (hy : ‖y‖ = 1) : ∃ t, γ t = y := by
  by_contra hne
  push_neg at hne
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  set w : ℝ → ℂ := fun t => -(γ t) / y with hw
  have hwn : ∀ t, ‖w t‖ = 1 := fun t => by simp [hw, norm_div, h1 t, hy]
  have hws : ∀ t, w t ∈ Complex.slitPlane := by
    intro t
    by_contra h
    have := gbps_eq_neg_one (hwn t) h
    apply hne t
    have e : -(γ t) / y = -1 := this
    field_simp at e
    linear_combination -e
  set h : ℝ → ℝ := fun t => Complex.arg (w t) with hh
  have hwc : Continuous w := (hγ.neg).div_const y
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (hws t)).comp hwc.continuousAt
  have hinj : ∀ t, ∃ ε > 0, InjOn h (ball t ε) := by
    intro t
    obtain ⟨ε, hε, hi⟩ := hloc t
    refine ⟨ε, hε, fun s hs u hu hsu => hi hs hu ?_⟩
    have := Complex.ext_norm_arg (by rw [hwn, hwn]) hsu
    simp only [hw] at this
    have := (div_left_inj' hy0).1 this
    exact neg_inj.1 this
  -- a global maximum
  obtain ⟨t₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.2 zero_le_one⟩ hhc.continuousOn
  have hper : ∀ t, h t = h (Int.fract t) := fun t => by
    simp only [hh, hw]
    rw [Int.fract, show t - (⌊t⌋ : ℝ) = t - (⌊t⌋ : ℝ) * 1 by ring, hp.sub_int_mul_eq]
  have hglob : ∀ t, h t ≤ h t₀ := fun t => by
    rw [hper t]
    exact hmax ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨ε, hε, hi⟩ := hinj t₀
  have hab : t₀ - ε / 2 ≤ t₀ + ε / 2 := by linarith
  have hsub : Icc (t₀ - ε / 2) (t₀ + ε / 2) ⊆ ball t₀ ε := fun s hs => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hiI : InjOn h (Icc (t₀ - ε / 2) (t₀ + ε / 2)) := hi.mono hsub
  have hl : t₀ - ε / 2 ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2) := left_mem_Icc.2 hab
  have hr : t₀ + ε / 2 ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2) := right_mem_Icc.2 hab
  have hm : t₀ ∈ Icc (t₀ - ε / 2) (t₀ + ε / 2) := ⟨by linarith, by linarith⟩
  rcases le_total (h (t₀ - ε / 2)) (h (t₀ + ε / 2)) with hle | hle
  · have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc hab hle hhc.continuousOn hiI
    have := hmono hm hr (by linarith)
    linarith [hglob (t₀ + ε / 2)]
  · have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc (f := fun t => -h t) hab (neg_le_neg hle)
      hhc.neg.continuousOn (fun s hs u hu hsu => hiI hs hu (by simpa using hsu))
    have := hmono hl hm (by linarith)
    simp only at this
    linarith [hglob (t₀ - ε / 2)]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

theorem solution (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (h1 : ∀ t, ‖γ t‖ = 1)
    (hloc : ∀ t, ∃ ε > 0, InjOn γ (ball t ε)) (y : ℂ) (hy : ‖y‖ = 1) : ∃ t, γ t = y :=
  surjOn_sphere_of_locallyInjective_loop_aux γ hγ hp h1 hloc y hy
