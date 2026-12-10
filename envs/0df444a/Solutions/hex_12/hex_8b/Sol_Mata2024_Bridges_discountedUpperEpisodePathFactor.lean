-- Prove2me | solution 1 for Mata2024.Bridges.discountedUpperEpisodePathFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:01:48.383296+00:00
-- url     : https://prove2.me/submissions/102561aa-2b61-45ff-98d4-e3a41a6842d5

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_99.hex_0d.Thm_Mata2024_Bridges_discountedOccupationTranslate
import Mathlib
open MeasureTheory Set Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (α : ℝ) (U D : WithTop ℝ≥0) (f g : ℝ≥0→ℝ) (T : WithTop ℝ≥0)
    (h : ∀ s : ℝ≥0, U=(s:WithTop ℝ≥0) →
      D=(s:WithTop ℝ≥0)+T ∧ ∀ u : ℝ≥0,(u:WithTop ℝ≥0)<T → f (s+u)=g u) :
    (∫ t in Ici (0:ℝ),
        if U≤(t.toNNReal:WithTop ℝ≥0) ∧ (t.toNNReal:WithTop ℝ≥0)<D
        then Real.exp (-α*t)*f t.toNNReal else 0) =
      disc α U * (∫ u in Ici (0:ℝ),
        if (u.toNNReal:WithTop ℝ≥0)<T then Real.exp (-α*u)*g u.toNNReal else 0) := by
  cases U using WithTop.recTopCoe with
  | top =>
    have hneg (t : ℝ) : ¬ ((⊤:WithTop ℝ≥0) ≤ (t.toNNReal:WithTop ℝ≥0) ∧
        (t.toNNReal:WithTop ℝ≥0)<D) := fun e => (WithTop.coe_lt_top _).not_ge e.1
    simp only [if_neg (hneg _),integral_zero,disc,if_true,zero_mul]
  | coe s =>
    obtain ⟨hD,hg⟩ := h s rfl
    rw [hD,disc,if_neg (WithTop.coe_ne_top (a:=s)),WithTop.untopD_coe]
    exact Mata2024.Bridges.discountedOccupationTranslate α s T f g hg
