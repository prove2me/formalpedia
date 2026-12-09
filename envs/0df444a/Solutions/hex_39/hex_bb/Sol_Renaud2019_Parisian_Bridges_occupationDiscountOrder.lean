-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationDiscountOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:56.9921+00:00
-- url     : https://prove2.me/submissions/ebd4e0b5-6c4b-48fa-b5f5-085aa4ff1f89

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Preterminal order alone controls exponentially weighted occupation;
an endpoint can be discarded because a singleton has Lebesgue mass zero. -/
theorem solution {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (s t : ℝ≥0) (hst : s ≤ t) (hUV : ∀ u < s, V u ω ≤ U u ω) :
    ENNReal.ofReal (Real.exp (-q*(t:ℝ)-p*(negativeOccupation V t ω).toReal)) ≤
      ENNReal.ofReal (Real.exp (-q*(s:ℝ)-p*(negativeOccupation U s ω).toReal)) := by
  let A (Z : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) := {v : ℝ | 0 < v ∧ v ≤ (r:ℝ) ∧ Z v.toNNReal ω < 0}
  have hFin : volume (A V t) ≠ ⊤ := ne_of_lt
    ((measure_mono (μ := volume) (show A V t ⊆ Icc (0:ℝ) (t:ℝ) from fun v hv => ⟨hv.1.le,hv.2.1⟩)).trans_lt isCompact_Icc.measure_lt_top)
  have he : A U s ⊆ A V t ∪ {(s:ℝ)} := by
    intro v hv
    rcases hv.2.1.eq_or_lt with he | hl
    · exact Or.inr he
    · exact Or.inl ⟨hv.1, hv.2.1.trans (by exact_mod_cast hst),
        (hUV v.toNNReal (by exact_mod_cast (show (v.toNNReal:ℝ) < (s:ℝ) by
          rwa [Real.coe_toNNReal _ hv.1.le]))).trans_lt hv.2.2⟩
  have hh : volume (A U s) ≤ volume (A V t) := by
    apply (measure_mono he).trans
    exact (measure_union_le _ _).trans (by simp)
  have hO := ENNReal.toReal_mono hFin hh
  have hqT : q*(s:ℝ) ≤ q*(t:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hq
  have hpO := mul_le_mul_of_nonneg_left hO hp
  change ENNReal.ofReal (Real.exp (-q*(t:ℝ)-p*(volume (A V t)).toReal)) ≤
    ENNReal.ofReal (Real.exp (-q*(s:ℝ)-p*(volume (A U s)).toReal))
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
