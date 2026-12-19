-- Prove2me | solution 1 for ProperEqExtensive.Sec4.telescope_util_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:43:35.496021+00:00
-- url     : https://prove2.me/submissions/21594e78-049b-41a3-b457-d8a6aa8c020a

import Mathlib

namespace ProperEqExtensive.Sec4

theorem telescope_util_mono' {E : Type} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ)
    (K : ℕ) (y p q : ℕ → E) (hstep : ∀ t < K, y (t + 1) = y t + p t - q t)
    (hmono : ∀ t < K, f (q t) ≤ f (p t)) :
    ∀ n ≤ K, f (y 0) ≤ f (y n) := by
  intro n hn
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 := ih (by omega)
    rw [hstep n (by omega), map_sub, map_add]
    have := hmono n (by omega)
    linarith

end ProperEqExtensive.Sec4

theorem solution {E : Type} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ)
    (K : ℕ) (y p q : ℕ → E) (hstep : ∀ t < K, y (t + 1) = y t + p t - q t)
    (hmono : ∀ t < K, f (q t) ≤ f (p t)) :
    ∀ n ≤ K, f (y 0) ≤ f (y n) :=
  ProperEqExtensive.Sec4.telescope_util_mono' f K y p q hstep hmono
