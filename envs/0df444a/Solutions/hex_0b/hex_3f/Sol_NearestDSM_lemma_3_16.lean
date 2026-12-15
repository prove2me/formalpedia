-- Prove2me | solution 1 for NearestDSM.lemma_3_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T22:06:04.68335+00:00
-- url     : https://prove2.me/submissions/1a819524-910f-4516-b96c-5ea710b46708
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Theorems.hex_73.hex_18.Thm_NearestDSM_lemma_3_16_equivClass_proximity
import Theorems.hex_26.hex_8a.Thm_NearestDSM_lemma_3_16_extremePoints_bound

open NearestDSM

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ys : Dual n)
    (hs : Fres Xh ys = 0) :
    ∃ ε₀ > 0, ∃ κ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ y : Dual n,
      Metric.infDist y (equivClass Xh ys) < ε →
        (∀ yt ∈ equivClass Xh y, Metric.infDist yt (equivClass Xh ys) < κ * ε) ∧
        (∀ yt ∈ Set.extremePoints ℝ (equivClass Xh y),
          Metric.infDist yt (Set.extremePoints ℝ (equivClass Xh ys)) < κ * ε) := by
  obtain ⟨ε₀, hε₀, κ₁, hκ₁, hpart1⟩ := lemma_3_16_equivClass_proximity Xh ys hs
  obtain ⟨κ₂, hκ₂, hpart2⟩ := lemma_3_16_extremePoints_bound Xh ys
  refine ⟨ε₀, hε₀, max κ₁ (κ₂ * κ₁), lt_of_lt_of_le hκ₁ (le_max_left _ _),
    fun ε hε hε_le y hy => ?_⟩
  have h1 := hpart1 y (hy.trans_le hε_le)
  refine ⟨fun yt hyt => ?_, fun yt hyt_ext => ?_⟩
  · calc
      Metric.infDist yt (equivClass Xh ys) ≤ κ₁ * Metric.infDist y (equivClass Xh ys) := h1 yt hyt
      _ < κ₁ * ε := mul_lt_mul_of_pos_left hy hκ₁
      _ ≤ max κ₁ (κ₂ * κ₁) * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  · have hyt : yt ∈ equivClass Xh y := hyt_ext.1
    calc
      Metric.infDist yt (Set.extremePoints ℝ (equivClass Xh ys))
        ≤ κ₂ * Metric.infDist yt (equivClass Xh ys) := hpart2 y yt hyt_ext
      _ ≤ κ₂ * (κ₁ * Metric.infDist y (equivClass Xh ys)) :=
        mul_le_mul_of_nonneg_left (h1 yt hyt) hκ₂.le
      _ < κ₂ * (κ₁ * ε) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hy hκ₁) hκ₂
      _ = (κ₂ * κ₁) * ε := (mul_assoc _ _ _).symm
      _ ≤ max κ₁ (κ₂ * κ₁) * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
