-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomBackwardWindow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:33:24.147239+00:00
-- url     : https://prove2.me/submissions/a06c1f56-3eaf-46b7-a84d-5494d2b8722c

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- Integrated supermultiplicative backward bound. -/
theorem solution (p : ℝ → ℝ) (x h c : ℝ)
    (hx : h < x) (hh : 0 < h) (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hSuper : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hSmall : ∀ t ∈ Ioo (0 : ℝ) h, c ≤ p t)
    (hi : IntegrableOn p (Ioo (x-h) x)) :
    c*(∫ t in Ioo (x-h) x, p t) ≤ h*p x := by
  rw [← integral_const_mul]
  have hineq := integral_mono_ae (μ := volume.restrict (Ioo (x-h) x))
    (hi.const_mul c) (integrable_const (p x)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have ht' : x-t ∈ Ioo (0 : ℝ) h := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := mul_le_mul_of_nonneg_right (hSmall _ ht') (hn t ht0)
      have h2 := hSuper t (x-t) ht0 ht'.1
      rw [show t+(x-t)=x by ring] at h2
      linarith)
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
    Real.volume_real_Ioo_of_le (a := x-h) (b := x) (by linarith), smul_eq_mul] at hineq
  have hhEq : x-(x-h) = h := by ring
  rw [hhEq] at hineq
  exact hineq
