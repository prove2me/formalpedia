-- Prove2me | solution 1 for TruncLowDeg.Recovery.lemma_6_6
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T10:30:23.567594+00:00
-- url     : https://prove2.me/submissions/54eef899-120f-40c3-9d6e-be1d27adf8e6

import Definitions.hex_fb.hex_4f.Def_TruncLowDeg_Recovery_Basic

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

open TruncLowDeg TruncLowDeg.Recovery

theorem solution : ¬ (∀ {d : ℕ} (μ : Vec d) (R : ℝ) (hμ : ‖μ‖ ≤ R) (Sig : Mat d)
    (hSig : Sig.PosDef) (a : ℝ) (ha : LoewnerLE Sig (a • (1 : Mat d))) (A : Mat d)
    (hA : A.IsSymm) (b : Vec d) (ε₁ ε₂ : ℝ) (h₁ : frob (A - Sig⁻¹) ≤ ε₁)
    (h₂ : ‖b - mulV Sig⁻¹ μ‖ ≤ ε₂) (hae : a * ε₁ ≤ 1 / 2),
    A.PosDef ∧ frob (invSqrt Sig * A⁻¹ * invSqrt Sig - 1) ≤ 2 * a * ε₁ ∧
      ‖mulV (invSqrt Sig) (mulV A⁻¹ b - μ)‖ ≤ 2 * Real.sqrt a * (ε₂ + R * ε₁)) := by
  intro H
  have hpd : (0 : Mat 0).PosDef :=
    ⟨Matrix.isHermitian_zero, fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
  have hle : LoewnerLE (0 : Mat 0) ((-1 : ℝ) • (1 : Mat 0)) := by
    unfold TruncLowDeg.Recovery.LoewnerLE
    rw [Subsingleton.elim ((-1 : ℝ) • (1 : Mat 0) - 0) 0]
    exact Matrix.PosSemidef.zero
  have hsymm : (0 : Mat 0).IsSymm := Matrix.isSymm_zero
  have hfrob : ∀ M : Mat 0, frob M = 0 := by
    intro M
    simp [TruncLowDeg.Recovery.frob]
  have hnorm : ∀ v : Vec 0, ‖v‖ = 0 := by
    intro v
    simp [EuclideanSpace.norm_eq]
  have h := (@H 0 0 0 (by rw [hnorm]) 0 hpd (-1) hle 0 hsymm 0 1 0
    (by rw [hfrob]; norm_num) (by rw [hnorm]) (by norm_num)).2.1
  rw [hfrob] at h
  norm_num at h
