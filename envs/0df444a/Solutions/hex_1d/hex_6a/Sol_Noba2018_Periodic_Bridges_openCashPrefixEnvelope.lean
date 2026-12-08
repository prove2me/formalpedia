-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.openCashPrefixEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:20:00.487423+00:00
-- url     : https://prove2.me/submissions/2c1b4a11-7538-43ae-8a35-0165a7d151da

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (x c b : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t → t < b → μ (Icc 0 t) ≤ ENNReal.ofReal (x+c*t)) :
    μ (Ico 0 b) ≤ ENNReal.ofReal (x+c*b) := by
  let I := {a : ℚ // (a : ℝ) < b}
  let S : I → Set ℝ := fun a => Icc 0 (a.1 : ℝ)
  have he : (⋃ a, S a) = Ico 0 b := by
    ext y
    simp only [mem_iUnion, mem_Ico, S, mem_Icc]
    constructor
    · rintro ⟨a, hy₀, hya⟩
      exact ⟨hy₀, hya.trans_lt a.2⟩
    · rintro ⟨hy₀, hyb⟩
      obtain ⟨u, hyu, hub⟩ := exists_rat_btwn hyb
      exact ⟨⟨u, hub⟩, hy₀, hyu.le⟩
  have hd : Directed (· ⊆ ·) S := by
    intro a u
    let j : I := ⟨max a.1 u.1, by
      exact_mod_cast (show (max (a.1 : ℝ) (u.1 : ℝ)) < b from max_lt a.2 u.2)⟩
    refine ⟨j, Icc_subset_Icc_right ?_, Icc_subset_Icc_right ?_⟩
    · exact_mod_cast (le_max_left a.1 u.1)
    · exact_mod_cast (le_max_right a.1 u.1)
  rw [← he, hd.measure_iUnion]
  apply iSup_le
  intro a
  change μ (Icc 0 (a.1 : ℝ)) ≤ _
  by_cases ha : 0 ≤ (a.1 : ℝ)
  · exact (h (a.1 : ℝ) ha a.2).trans
      (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_left a.2.le hc) x))
  · rw [Icc_eq_empty ha, measure_empty]
    exact bot_le
