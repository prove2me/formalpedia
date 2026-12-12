-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_lemma_A_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:37:40.958435+00:00
-- url     : https://prove2.me/submissions/791a7e2a-844a-4979-a745-ff355e03054b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6b.hex_a3.Thm_ExPostPrivacy_gaussian_test_process
import Theorems.hex_c5.hex_a0.Thm_ExPostPrivacy_continuous_log_max
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) (β : ℝ) (hb : 0 < β) (hb' : β < 1)
    (γ : ℝ) (hg : 0 < γ) :
    μ {w | ∃ t : ℝ≥0, mix t γ β ≤ B t w} ≤ ENNReal.ofReal β ∧
    μ {w | ∃ t : ℝ≥0, mix t γ β ≤ |B t w|} = ENNReal.ofReal β := by
  obtain ⟨h0,ht,hl,hm⟩ := gaussian_test_process μ B hB 0 (1/γ) (by positivity)
    (Or.inr (by positivity))
  have h := continuous_log_max μ _ h0 ht hl hm (-Real.log β)
    (neg_pos.mpr (Real.log_neg hb hb'))
  rw [neg_neg,Real.exp_log hb] at h
  suffices H : μ {w | ∃ t : ℝ≥0, mix t γ β ≤ |B t w|} = ENNReal.ofReal β by
    refine ⟨le_trans (measure_mono ?_) H.le,H⟩
    rintro w ⟨t,hw⟩
    exact ⟨t,hw.trans (le_abs_self _)⟩
  refine Eq.trans (congrArg μ ?_) h
  ext w
  apply exists_congr
  intro t
  have hp : 0 < (t : ℝ) + γ := by positivity
  have he : 1 + 1/γ * (t : ℝ) = ((t : ℝ)+γ)/γ := by field_simp; ring
  have hx : (1/γ * (B t w)^2)/(2*(((t : ℝ)+γ)/γ)) =
      (B t w)^2 / (2*((t : ℝ)+γ)) := by field_simp
  simp only [mix, Real.sqrt_le_iff, abs_nonneg, true_and, sq_abs, mul_zero, zero_mul,
    zero_pow (by decide : 2 ≠ 0), zero_add, sub_zero, he, hx,
    Real.log_div hp.ne' (show γ * β^2 ≠ 0 by positivity), Real.log_div hp.ne' hg.ne',
    Real.log_mul hg.ne' (pow_ne_zero 2 hb.ne'), Real.log_pow, Nat.cast_ofNat]
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2*((t : ℝ)+γ))]
  constructor <;> intro hi <;> linarith
