-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomForwardWindow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:33:24.394808+00:00
-- url     : https://prove2.me/submissions/c3a52cbb-b5fa-4c36-9749-84085cdcf231

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- Integrated supermultiplicative forward bound. -/
theorem solution (p : ℝ → ℝ) (x h c : ℝ)
    (hx : 0 < x) (hh : 0 < h) (hc : 0 ≤ p x)
    (hSuper : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hSmall : ∀ t ∈ Ioo (0 : ℝ) h, c ≤ p t)
    (hi : IntegrableOn p (Ioo x (x+h))) :
    h*c*p x ≤ ∫ t in Ioo x (x+h), p t := by
  have hineq := integral_mono_ae (μ := volume.restrict (Ioo x (x+h)))
    (integrable_const (c*p x)) hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' : t-x ∈ Ioo (0 : ℝ) h := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := mul_le_mul_of_nonneg_right (hSmall _ ht') hc
      have h2 := hSuper x (t-x) hx ht'.1
      rw [show x+(t-x)=t by ring] at h2
      linarith)
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
    Real.volume_real_Ioo_of_le (a := x) (b := x+h) (by linarith), smul_eq_mul] at hineq
  have hhEq : x+h-x = h := by ring
  rw [hhEq] at hineq
  simpa only [mul_assoc] using hineq
