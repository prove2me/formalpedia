-- Prove2me | solution 1 for DaviesMFHeis.lemma_D_6
-- status  : ACCEPTED   (disprove)
-- author  : @joaobasso
-- created : 2026-12-10T20:25:46.276064+00:00
-- url     : https://prove2.me/submissions/8c1ca931-b0cd-4a10-89db-07d7982a5e71

/- The endpoint term in the published Lean target is inside the integral. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum
open Set

theorem solution : ¬ (∀ (h : ℝ → ℝ) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hC : ContDiffOn ℝ 1 h (Icc 0 1)) (d : ℕ) (t : Fin (d + 2) → ℝ) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (d + 1)) = 1) (htm : Monotone t)
    (hmono : ∀ k : Fin (d + 1), MonotoneOn h (Icc (t k.castSucc) (t k.succ)) ∨
      AntitoneOn h (Icc (t k.castSucc) (t k.succ)))
    (N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) (hx01 : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔx : ∀ i j, i ≠ j → Δ ≤ |x i - x j|) (j l : Fin N) (hjl : j ≤ l),
    ∑ i ∈ Finset.Icc j l, h (x i) ≤
      Δ⁻¹ * ∫ y in x j..x l, h y + (d + 1) * sSup (h '' Icc (x j) (x l))) := by
  intro H
  have bad := H (fun _ => (1 : ℝ)) (by simp) (by fun_prop)
    0 (fun i => (i.val : ℝ)) (by norm_num) (by norm_num) (fun i j h => Nat.cast_le.mpr (show i.val ≤ j.val from h))
    (fun _ => Or.inl (fun _ _ _ _ _ => le_rfl))
    1 (fun _ => (0 : ℝ)) (fun i j hij => by omega) (by simp)
    1 zero_lt_one (fun i j h => (h (Subsingleton.elim i j)).elim)
    0 0 le_rfl
  norm_num at bad

