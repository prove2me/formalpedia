-- Prove2me | solution 1 for SalesEffort.inequality_OA_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:19:19.420973+00:00
-- url     : https://prove2.me/submissions/5d20df8b-5232-4a54-9683-ba2c9aebf301

import Mathlib
import Definitions.hex_19.hex_ec.Def_SalesEffort_Model

open Set SalesEffort

private theorem state_derivative (M : Model) (J : ℝ → ℕ → ℝ) (hJ : IsHJBSolution M J)
    (lam : ℝ → ℕ → ℝ) (hlam : IsRateFn M J lam) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => J s n)
      (lam t n * marginal M J t n - M.c (lam t n)) (Ici 0) t := by
  have hOpt := hlam t ht n
  cases n with
  | zero =>
    have hStar : IsOptRate M M.p M.lstar := M.lstar_max
    have hOptZero : IsOptRate M M.p (lam t 0) := by
      simpa [marginal] using hOpt
    have hValue : M.lstar * M.p - M.c M.lstar = lam t 0 * M.p - M.c (lam t 0) :=
      le_antisymm (hOptZero.2 _ hStar.1) (hStar.2 _ hOptZero.1)
    have hAffine : HasDerivWithinAt (fun s => M.b + (M.lstar * M.p - M.c M.lstar) * s)
        (M.lstar * M.p - M.c M.lstar) (Ici 0) t :=
      ((hasDerivAt_const_mul (x := t) (M.lstar * M.p - M.c M.lstar)).const_add M.b).hasDerivWithinAt
    have hBoundary := hAffine.congr_of_mem (fun s hs => hJ.2.1 s hs) ht
    simpa [marginal, hValue] using hBoundary
  | succ n =>
    obtain ⟨v, hv, hMax⟩ := hJ.2.2 (n + 1) (by omega) t ht
    have hGreatest : IsGreatest
        ((fun l => l * marginal M J t (n + 1) - M.c l) '' Icc M.lo M.hi) v := by
      simpa [marginal] using hMax
    have hValue : v = lam t (n + 1) * marginal M J t (n + 1) - M.c (lam t (n + 1)) := by
      apply le_antisymm
      · obtain ⟨l, hl, rfl⟩ := hGreatest.1
        exact hOpt.2 l hl
      · exact hGreatest.2 ⟨_, hOpt.1, rfl⟩
    rwa [hValue] at hv

/-- Inequality (OA.1) follows by testing each state's optimal rate in the other state. -/
theorem solution (M : Model) (J : ℝ → ℕ → ℝ) (hJ : IsHJBSolution M J)
    (lam : ℝ → ℕ → ℝ) (hlam : IsRateFn M J lam) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => marginal M J s (n + 1)) d (Ici 0) t ∧
      lam t (n + 1) * (marginal M J t n - marginal M J t (n + 1)) ≤ d ∧
      d ≤ lam t n * (marginal M J t n - marginal M J t (n + 1)) := by
  have hPrev := state_derivative M J hJ lam hlam n t ht
  have hNext := state_derivative M J hJ lam hlam (n + 1) t ht
  refine ⟨(lam t n * marginal M J t n - M.c (lam t n)) -
    (lam t (n + 1) * marginal M J t (n + 1) - M.c (lam t (n + 1))), ?_, ?_, ?_⟩
  · have hMarginal : (fun s => marginal M J s (n + 1)) =
        (fun s => J s n) - (fun s => J s (n + 1)) := by
      funext s
      simp [marginal]
    rw [hMarginal]
    exact hPrev.sub hNext
  · have hLower := (hlam t ht n).2 (lam t (n + 1)) (hlam t ht (n + 1)).1
    linarith only [hLower]
  · have hUpper := (hlam t ht (n + 1)).2 (lam t n) (hlam t ht n).1
    linarith only [hUpper]
