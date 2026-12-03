-- Prove2me | solution 1 for APFPaper5.K1.Foundation.turn_number_in_mark_space
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T21:57:51.466762+00:00
-- url     : https://prove2.me/submissions/bbcbc3e0-3a35-49d1-92a4-52fe96727c4d

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem solution (B : V → V → ℝ) (hB : IsBilinear B) (e z w : V) (T : V → V)
    (alpha x y : ℝ)
    (hee : B e e = 2) (hzz : B z z = 2) (hww : B w w = 2)
    (hez : B e z = 0) (hze : B z e = 0) (hew : B e w = 0) (hwe : B w e = 0)
    (hzw : B z w = 0) (hwz : B w z = 0)
    (hTadd : ∀ a b : V, T (a + b) = T a + T b)
    (hTsmul : ∀ (r : ℝ) (a : V), T (r • a) = r • T a)
    (hiso : ∀ a b : V, B (T a) (T b) = B a b) (hTe : T e = e)
    (hTz : T z = alpha • e + x • z + y • w) :
    alpha = 0 ∧ x * x + y * y = 1 ∧
      B ((1 / 2 : ℝ) • (e + z)) (T ((1 / 2 : ℝ) • (e + z))) = (1 + x) / 2 ∧
      B ((1 / 2 : ℝ) • (e + (-1 : ℝ) • z)) (T ((1 / 2 : ℝ) • (e + z))) = (1 - x) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hα : alpha = 0 := by
    have h := hiso z e
    rw [hTe, hTz] at h
    simp only [h1, h2, hee, hze, hwe] at h
    linarith
  have hunit : x * x + y * y = 1 := by
    have h := hiso z z
    rw [hTz, hα, zero_smul, zero_add] at h
    simp only [h1, h2, h3, h4, hzz, hww, hzw, hwz] at h
    linarith
  have hTp : T ((1 / 2 : ℝ) • (e + z)) = (1 / 2 : ℝ) • (e + (x • z + y • w)) := by
    rw [hTsmul, hTadd, hTe, hTz, hα, zero_smul, zero_add]
  refine ⟨hα, hunit, ?_, ?_⟩
  · rw [hTp]
    simp only [h1, h2, h3, h4, hee, hzz, hez, hze, hew, hzw]
    ring
  · rw [hTp]
    simp only [h1, h2, h3, h4, hee, hzz, hez, hze, hew, hzw]
    ring
