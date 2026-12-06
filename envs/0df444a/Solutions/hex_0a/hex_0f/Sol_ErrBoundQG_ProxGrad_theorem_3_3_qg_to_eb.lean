-- Prove2me | solution 1 for ErrBoundQG.ProxGrad.theorem_3_3_qg_to_eb
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:32:00.812958+00:00
-- url     : https://prove2.me/submissions/685587f5-7499-44be-8ddf-0b2b0eee95f7

import Mathlib
import Definitions.hex_5a.hex_e5.Def_ErrBoundQG_ProxGrad_Setting

open ErrBoundQG.ProxGrad

theorem solution {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EReal)
    (hh : RockafellarMaxMono.Shared.ProperConvex h) (hhc : LowerSemicontinuous h)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S = minSet h) (hSne : S.Nonempty)
    (hstar : ℝ) (hhstar : ∀ x ∈ S, h x = (hstar : EReal)) (ν : ℝ) (hν : 0 < ν)
    (α : ℝ) (hα : 0 < α) (hQG : QuadGrowth h S hstar α ν) :
    SubdiffErrorBound h S hstar (2 * α⁻¹) ν := by
  intro x hx v hv
  obtain ⟨hlt, hsub⟩ := hv
  set a := (h x).toReal
  have hxa : h x = (a : EReal) := (EReal.coe_toReal hlt.ne (hh.1 x)).symm
  have hq := hQG x hx
  rw [hxa] at hq
  have hq' : hstar + α / 2 * Metric.infDist x S ^ 2 ≤ a := EReal.coe_le_coe_iff.mp hq
  have key : ∀ s ∈ S, a - hstar ≤ ‖v‖ * dist x s := by
    intro s hs
    have h1 := hsub s
    rw [hxa, hhstar s hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have h2 := abs_real_inner_le_norm v (s - x)
    rw [norm_sub_rev, ← dist_eq_norm] at h2
    linarith [neg_abs_le (inner ℝ v (s - x))]
  set d := Metric.infDist x S
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have hmain : α / 2 * d ^ 2 ≤ ‖v‖ * d := by
    rcases (norm_nonneg v).eq_or_lt with hv0 | hvpos
    · obtain ⟨s, hs⟩ := hSne
      have := key s hs
      rw [← hv0] at this ⊢
      nlinarith [sq_nonneg d]
    · have hle : (a - hstar) / ‖v‖ ≤ d := by
        rw [Metric.le_infDist hSne]
        intro s hs
        rw [div_le_iff₀ hvpos]
        linarith [key s hs]
      have := (div_le_iff₀ hvpos).mp hle
      nlinarith
  rcases hd0.eq_or_lt with hd | hd
  · rw [← hd]; positivity
  · have h3 : α / 2 * d ≤ ‖v‖ := by nlinarith
    rw [show 2 * α⁻¹ * ‖v‖ = ‖v‖ / (α / 2) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
