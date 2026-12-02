-- Prove2me | solution 1 for GMRDiversity.lemma_2_truncation
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:11:58.830897+00:00
-- url     : https://prove2.me/submissions/8e12850f-d61b-4631-82e0-bfe821d019ab

import Mathlib
import Definitions.hex_b7.hex_6b.Def_GMRDiversity_value
import Definitions.hex_a0.hex_d3.Def_GMRDiversity_expectedHit

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive

namespace Dev.Val

/-- the event "target already queried" -/
def Ev {n : ℕ} : Set (List (Cand n) × Bool) := {s | s.2 = true}

theorem roundStep_support_flag {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (t : ℕ)
    (s : List (Cand n) × Bool) (hs : s.2 = true) :
    (roundStep π x t s).toOuterMeasure Ev = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro s' hs'
  unfold roundStep at hs'
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hs'
  obtain ⟨a, -, z, -, P', -, rfl⟩ := hs'
  simp [Ev, hs]

theorem runLaw_succ {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T : ℕ) :
    runLaw π x (T + 1) = (runLaw π x T).bind (roundStep π x (T + 1)) := rfl

theorem outer_le_one {α : Type*} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a, S.indicator p a ≤ ∑' a, p a := ENNReal.tsum_le_tsum (fun a => Set.indicator_le_self _ _ a)
    _ = 1 := p.tsum_coe

theorem mass_mono {n w : ℕ} (π : LivePoolPolicy n w) (x : V n) (T : ℕ) :
    (runLaw π x T).toOuterMeasure Ev ≤ (runLaw π x (T + 1)).toOuterMeasure Ev := by
  rw [runLaw_succ, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs : s ∈ (Ev (n := n))
  · rw [Set.indicator_of_mem hs, roundStep_support_flag π x (T + 1) s hs, mul_one]
  · rw [Set.indicator_of_notMem hs]; exact bot_le

theorem value_mono {n w : ℕ} (π : LivePoolPolicy n w) (T : ℕ) :
    value π T ≤ value π (T + 1) := by
  unfold value
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)
  · exact mass_mono π x T

end Dev.Val
end GMRDiversity
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Val

theorem chk_lemma_2_truncation {n w : ℕ} (π : LivePoolPolicy n w) (K : ℝ)
    (hK : expectedHit π ≤ ENNReal.ofReal K) :
    2 / 3 ≤ value π ⌈3 * K⌉₊ := by
  by_contra hlt
  push Not at hlt
  set N := ⌈3 * K⌉₊ with hN
  have hmono : Monotone (value π) := monotone_nat_of_le_succ (value_mono π)
  have hge : ∀ t ∈ Finset.range (N + 1), ENNReal.ofReal (1 / 3) ≤ ENNReal.ofReal (1 - value π t) := by
    intro t ht
    have : value π t ≤ value π N := hmono (by simpa [Nat.lt_succ_iff] using ht)
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hsum : ∑ t ∈ Finset.range (N + 1), ENNReal.ofReal (1 / 3) ≤ expectedHit π :=
    (Finset.sum_le_sum hge).trans (ENNReal.sum_le_tsum _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h1 : ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * (1 / 3)) ≤ ENNReal.ofReal K := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact hsum.trans hK
  have hpos : 0 < ((N + 1 : ℕ) : ℝ) * (1 / 3) := by positivity
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at h1
    exact absurd h1 (not_le.mpr (ENNReal.ofReal_pos.mpr hpos))
  rw [ENNReal.ofReal_le_ofReal_iff hK0] at h1
  have h3 : 3 * K ≤ N := Nat.le_ceil _
  push_cast at h1
  linarith

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2_truncation := @GMRDiversity.chk_lemma_2_truncation
