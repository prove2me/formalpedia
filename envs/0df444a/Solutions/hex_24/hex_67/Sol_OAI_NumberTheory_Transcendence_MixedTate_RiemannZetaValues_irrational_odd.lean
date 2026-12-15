-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.irrational_odd
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T09:13:55.243159+00:00
-- url     : https://prove2.me/submissions/c3277045-8c5f-48cb-a0ef-e5973d5eec2d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_29.hex_ad.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_algebraicIndependent_pi_oddZeta
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.NumberTheory.Real.Irrational

open OAI.NumberTheory.Transcendence.MixedTate in
theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x := by
  obtain _ | n := n
  · omega
  have ht : Transcendental ℚ (riemannZeta (2 * n + 3)) :=
    (Hoffman.algebraicIndependent_pi_oddZeta.transcendental (some n)).restrictScalars
      (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hs : (1 : ℝ) < ((2 * n + 3 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < 2 * n + 3)
  have he : riemannZeta (2 * n + 3) =
      ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * n + 3) : ℝ) : ℂ) := by
    have := zeta_eq_tsum_one_div_nat_add_one_cpow hs
    push_cast at this ⊢
    rw [this]
    refine tsum_congr fun m => ?_
    norm_cast
  refine ⟨∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ (2 * n + 3), ?_, ?_⟩
  · apply Transcendental.irrational
    apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
    rw [he] at ht
    exact ht
  · rw [show (2 * ((n + 1 : ℕ) : ℂ) + 1) = 2 * n + 3 by push_cast; ring, he]
