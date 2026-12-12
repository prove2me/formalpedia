-- Prove2me | solution 1 for MindUploadingTheory.stable_target_inverse_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:11:12.386733+00:00
-- url     : https://prove2.me/submissions/7abb8f6a-fc48-44cb-a306-29c7023b7a4a

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Field.Basic

theorem solution
    {X Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    (g : X → Y) (h : X → Z) (c : ℝ) (hc : 0 < c) :
    (∃ D : Set.range g → Z,
      (∀ x : X, D ⟨g x, ⟨x, rfl⟩⟩ = h x) ∧
      (∀ u v : Set.range g,
        dist (D u) (D v) ≤ dist (u : Y) (v : Y) / c)) ↔
    (∀ x x' : X, c * dist (h x) (h x') ≤ dist (g x) (g x')) := by
  constructor
  · rintro ⟨D, hD, hLip⟩ x x'
    have he := hLip ⟨g x, ⟨x, rfl⟩⟩ ⟨g x', ⟨x', rfl⟩⟩
    simp only [hD] at he
    simpa [mul_comm] using (le_div_iff₀ hc).mp he
  · intro hh
    classical
    let pre (u : Set.range g) := u.property.choose
    have hpre (u : Set.range g) : g (pre u) = u.val := u.property.choose_spec
    have hfiber (x x' : X) (he : g x = g x') : h x = h x' := by
      have hdist := hh x x'
      rw [he, dist_self] at hdist
      have hd : dist (h x) (h x') ≤ 0 :=
        nonpos_of_mul_nonpos_right hdist hc
      exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    refine ⟨fun u => h (pre u), ?_, ?_⟩
    · intro x
      exact hfiber _ _ (hpre ⟨g x, ⟨x, rfl⟩⟩)
    · intro u v
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm]
      simpa only [hpre] using hh (pre u) (pre v)
