-- Prove2me | solution 1 for ATG.robust_cut_rank
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T10:22:50.769938+00:00
-- url     : https://prove2.me/submissions/78820506-ff7a-4444-99cd-d182e0dc0174

import Mathlib
import Definitions.hex_d3.hex_bc.Def_ATG_Core

open ATG

theorem solution : ¬ (∀ {m n : ℕ} (Y Z G E : Matrix (Fin m) (Fin n) ℝ)
    (b q : ℕ) (ε : ℝ) (hdecomp : Y = Z + G + E)
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) * (2 : ℝ) ^ (-(b : ℤ)))
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ (q : ℤ))
    (hε : 0 ≤ ε ∧ ε < 1) (hnorm : frobeniusNorm E ≤ ε * frobeniusNorm Y),
    let r := Y.rank; let R := Z.rank
    (R : ℝ) ≥ (1 - ε ^ 2) * (r : ℝ) *
      ((q : ℝ) - log2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / ((q : ℝ) + (b : ℝ))) := by
  intro H
  have hY : (Matrix.of fun _ _ => (2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by
    have hu : IsUnit (Matrix.of fun _ _ => (2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
  have h := @H 1 1 (Matrix.of fun _ _ => (2 : ℝ)) 0 (Matrix.of fun _ _ => (2 : ℝ)) 0 0 1 0
    (by simp) (fun i j => ⟨0, by simp⟩) (fun i j => ⟨1, by norm_num⟩) ⟨le_refl 0, by norm_num⟩
    (by simp [ATG.frobeniusNorm])
  simp only [Matrix.rank_zero, hY, ATG.log2] at h
  norm_num at h
