-- Prove2me | solution 1 for EqTransfers.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-17T06:11:02.052666+00:00
-- url     : https://prove2.me/submissions/f30aed38-9a79-481a-9f58-b11bad85ce84

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

theorem solution {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (hne : X.Nonempty) (hcl : IsClosed X) (hcv : Convex ℝ X)
    (x0 x2 u : EuclideanSpace ℝ (Fin n)) (hx0 : x0 ∈ X) (hx2 : x2 ∈ X)
    (lam : ℝ) (hlam : 0 < lam) (x1 : EuclideanSpace ℝ (Fin n)) (hx1 : x1 ∈ X)
    (hproj : ∀ y ∈ X, ‖x1 - (x0 + lam • u)‖ ≤ ‖y - (x0 + lam • u)‖) :
    lam * inner ℝ u (x2 - x1) ≤
      1 / 2 * (‖x2 - x0‖ ^ 2 - ‖x2 - x1‖ ^ 2 - ‖x1 - x0‖ ^ 2) := by
  let z := x0 + lam • u
  letI : Nonempty X := ⟨⟨x1, hx1⟩⟩
  have hb : BddBelow (Set.range (fun y : X => ‖z - (y : EuclideanSpace ℝ (Fin n))‖)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact norm_nonneg _
  have hi : ‖z - x1‖ = ⨅ y : X, ‖z - (y : EuclideanSpace ℝ (Fin n))‖ := by
    refine le_antisymm (le_ciInf ?_) (ciInf_le hb (⟨x1,hx1⟩ : X))
    intro y
    simpa [z, norm_sub_rev] using hproj y y.property
  have h := (norm_eq_iInf_iff_real_inner_le_zero hcv hx1).mp hi x2 hx2
  have hz : z - x1 = lam • u - (x1 - x0) := by dsimp [z]; abel
  rw [hz, inner_sub_left, real_inner_smul_left] at h
  have he : (x1 - x0) + (x2 - x1) = x2 - x0 := by abel
  have hsq := norm_add_sq_real (x1 - x0) (x2 - x1)
  rw [he] at hsq
  linarith [h, hsq]

