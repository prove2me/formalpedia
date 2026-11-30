-- Prove2me | solution 1 for hurwitz_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:51.746898+00:00
-- url     : https://prove2.me/submissions/5590dd4f-e53e-4fce-8e35-c87a3bf99aa7

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {a : ℂ} {r : ℝ} (hr : 0 < r) (hF : ∀ i, DifferentiableOn ℂ (F i) (closedBall a r))
    (hF0 : ∀ i, ∀ z ∈ closedBall a r, F i z ≠ 0)
    (hconv : TendstoUniformlyOn F g l (closedBall a r))
    (hg : ContinuousOn g (sphere a r)) (hg0 : ∀ z ∈ sphere a r, g z ≠ 0) : g a ≠ 0 := by
  obtain ⟨z1, hz1, hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) hg.norm
  set m := ‖g z1‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (hg0 z1 hz1)
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  obtain ⟨i, hi⟩ := (hconv (m / 2) (by positivity)).exists
  have hbd : ∀ z ∈ sphere a r, ‖(F i z)⁻¹‖ ≤ 2 / m := by
    intro z hz
    have h1 : m ≤ ‖g z‖ := hmin hz
    have h2 : ‖g z - F i z‖ < m / 2 := by
      rw [← dist_eq_norm]; exact hi z (sphere_subset_closedBall hz)
    have h3 : m / 2 ≤ ‖F i z‖ := by
      have := norm_sub_norm_le (g z) (g z - F i z)
      simp only [sub_sub_cancel] at this
      linarith
    rw [norm_inv]
    calc ‖F i z‖⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) h3
      _ = 2 / m := by rw [inv_div]
  have hd : DiffContOnCl ℂ (fun z => (F i z)⁻¹) (ball a r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball a hr.ne']
    exact (hF i).inv (hF0 i)
  have hFa : ‖(F i a)⁻¹‖ ≤ 2 / m :=
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (by rw [frontier_ball a hr.ne']; exact hbd) (subset_closure (mem_ball_self hr))
  have hFa' : m / 2 ≤ ‖F i a‖ := by
    have hne : F i a ≠ 0 := hF0 i a (mem_closedBall_self hr.le)
    rw [norm_inv] at hFa
    have hpos : 0 < ‖F i a‖ := norm_pos_iff.2 hne
    rw [inv_le_comm₀ hpos (by positivity), inv_div] at hFa
    exact hFa
  have hga : ‖g a - F i a‖ < m / 2 := by
    rw [← dist_eq_norm]; exact hi a (mem_closedBall_self hr.le)
  intro h0
  rw [h0, zero_sub, norm_neg] at hga
  linarith
