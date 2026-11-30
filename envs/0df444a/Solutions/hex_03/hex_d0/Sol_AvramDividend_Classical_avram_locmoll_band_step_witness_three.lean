-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_step_witness_three
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:16:08.437838+00:00
-- url     : https://prove2.me/submissions/bc700746-a2e2-44a1-aff2-5cb9c3ccf02b

import Mathlib
import Theorems.hex_37.hex_af.Thm_AvramDividend_Classical_avram_locmoll_band_step_indicator_value
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    (v : ℕ → ℕ → ℝ) (k : ℕ → ℕ) (H : ℝ)
    (hcell : ∀ n t, t ∈ Ioc 0 H →
      ∃ i ∈ Finset.range (k n), t ∈ Ioc (v n i) (v n (i+1)) ∧
        ∀ j ∈ Finset.range (k n), t ∈ Ioc (v n j) (v n (j+1)) → j = i)
    (a0 b0 c0 : ℝ) (A B C : ℕ → ℕ → ℝ) :
    ∃ a b c : ℕ → ℝ → ℝ,
      (∀ n, Measurable (a n) ∧ Measurable (b n) ∧ Measurable (c n)) ∧
      (∀ n, a n 0 = a0 ∧ b n 0 = b0 ∧ c n 0 = c0) ∧
      (∀ n t, t ∈ Ioc 0 H → ∃ i ∈ Finset.range (k n),
        t ∈ Ioc (v n i) (v n (i+1)) ∧
        a n t = A n i ∧ b n t = B n i ∧ c n t = C n i) := by 
  classical
  let W : ℝ → (ℕ → ℕ → ℝ) → ℕ → ℝ → ℝ := fun d f n t =>
    if t = 0 then d else ∑ i ∈ Finset.range (k n),
      (Ioc (v n i) (v n (i+1))).indicator (fun _ => f n i) t
  have hm : ∀ d f n, Measurable (W d f n) := by
    intro d f n
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (avram_locmoll_band_step_indicator_value (v n) (k n) (f n)).1
  refine ⟨W a0 A, W b0 B, W c0 C, fun n => ⟨hm _ _ _,hm _ _ _,hm _ _ _⟩,
    fun n => by simp [W], ?_⟩
  intro n t ht
  obtain ⟨i,hi,hv,hu⟩ := hcell n t ht
  have hn : t ≠ 0 := ne_of_gt ht.1
  have ha := (avram_locmoll_band_step_indicator_value (v n) (k n) (A n)).2 t i hi hv hu
  have hb := (avram_locmoll_band_step_indicator_value (v n) (k n) (B n)).2 t i hi hv hu
  have hc := (avram_locmoll_band_step_indicator_value (v n) (k n) (C n)).2 t i hi hv hu
  exact ⟨i,hi,hv,by simpa only [W,if_neg hn] using ha,
    by simpa only [W,if_neg hn] using hb,by simpa only [W,if_neg hn] using hc⟩
