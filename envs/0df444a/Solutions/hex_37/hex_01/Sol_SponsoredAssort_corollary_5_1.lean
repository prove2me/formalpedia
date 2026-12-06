-- Prove2me | solution 1 for SponsoredAssort.corollary_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T21:22:28.462567+00:00
-- url     : https://prove2.me/submissions/4b85c78f-7c03-4efe-a5b6-613c1d94c94a

import Mathlib
import Definitions.hex_07.hex_1a.Def_SponsoredAssort_IsIC
import Definitions.hex_3d.hex_cd.Def_SponsoredAssort_supp
import Definitions.hex_09.hex_78.Def_SponsoredAssort_others

open scoped NNReal

namespace SponsoredAssort

lemma cor51_cp {n : ℕ} (U : Finset (Fin n)) (u : Attr n) (i : Fin n) (h : i ∈ U) :
    choiceProb U u i = (u i : ℝ) / (u i + others u i U) := by
  simp only [choiceProb, others, h, if_true]
  rw [← Finset.add_sum_erase U _ h]
  ring_nf

lemma cor51_oth {n : ℕ} (v : Attr n) (i : Fin n) (y : ℝ≥0) (U : Finset (Fin n)) :
    others (Function.update v i y) i U = others v i U := by
  unfold others
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma cor51_oth_pos {n : ℕ} (v : Attr n) (i : Fin n) (U : Finset (Fin n)) :
    1 ≤ others v i U := by
  unfold others
  have : (0 : ℝ) ≤ ∑ j ∈ U.erase i, (v j : ℝ) := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  linarith

end SponsoredAssort

open SponsoredAssort in
theorem solution {n : ℕ} (r : Fin n → ℝ) (m : Mechanism n) (hIC : IsIC r m) (i : Fin n)
    (hr : 0 < r i) (v : Attr n) (S : Finset (Fin n)) (hS : m.alloc v = S) (hiS : i ∈ S)
    (hvi : 0 < v i)
    (hsq : ∀ T ∈ supp m i v, i ∈ T → (v i : ℝ) ^ 2 < others v i S * others v i T)
    (htie : ∀ T ∈ supp m i v, i ∈ T → T ≠ S → others v i T ≠ others v i S)
    (y : ℝ≥0) (hy : v i ≤ y)
    (hlo : ∀ T ∈ supp m i v, i ∈ T → others v i T < others v i S →
      others v i S * others v i T / (v i : ℝ) < y)
    (hhi : ∀ T ∈ supp m i v, i ∈ T → others v i S < others v i T →
      (y : ℝ) < others v i S * others v i T / (v i : ℝ)) :
    m.alloc (Function.update v i y) = S := by
  set T := m.alloc (Function.update v i y) with hTdef
  have hTsupp : T ∈ supp m i v := ⟨y, rfl⟩
  by_contra hTS
  have hyx : (v i : ℝ) < y := by
    rcases (show (v i : ℝ) ≤ y from hy).lt_or_eq with h | h
    · exact h
    · exfalso; apply hTS
      have : y = v i := (NNReal.coe_injective h).symm
      rw [hTdef, this, Function.update_eq_self, hS]
  set w := Function.update v i y with hw
  have h1 := hIC i v y
  have h2 := hIC i w (v i)
  simp only [utility] at h1 h2
  have ew : Function.update w i (v i) = v := by
    rw [hw, Function.update_idem, Function.update_eq_self]
  have wi : w i = y := by rw [hw, Function.update_self]
  rw [Function.update_eq_self, hS] at h1
  rw [ew, wi, hS] at h2
  have ew2 : Function.update w i y = w := by rw [hw, Function.update_idem]
  rw [ew2] at h2
  rw [← hTdef] at h1 h2
  have key : choiceProb S w i - choiceProb T w i ≤ choiceProb S v i - choiceProb T v i := by
    have : r i * (choiceProb S w i - choiceProb T w i) ≤
        r i * (choiceProb S v i - choiceProb T v i) := by linarith
    exact le_of_mul_le_mul_left this hr
  set x : ℝ := (v i : ℝ) with hx
  have hx0 : (0 : ℝ) < x := hvi
  have hwy : ((w i : ℝ≥0) : ℝ) = y := by rw [wi]
  set A := others v i S with hA
  have hA1 : 1 ≤ A := cor51_oth_pos v i S
  rw [cor51_cp S v i hiS, cor51_cp S w i hiS, cor51_oth, hwy, ← hx, ← hA] at key
  by_cases hiT : i ∈ T
  · set B := others v i T with hB
    have hB1 : 1 ≤ B := cor51_oth_pos v i T
    rw [cor51_cp T v i hiT, cor51_cp T w i hiT, cor51_oth, hwy, ← hx, ← hB] at key
    have hy0 : (0 : ℝ) < y := hx0.trans hyx
    have hxA : 0 < x + A := by linarith
    have hxB : 0 < x + B := by linarith
    have hyA : 0 < (y : ℝ) + A := by linarith
    have hyB : 0 < (y : ℝ) + B := by linarith
    have hid : x / (x + A) - x / (x + B) - ((y : ℝ) / (y + A) - y / (y + B)) =
        (B - A) * (y - x) * (x * y - A * B) / ((x + A) * (x + B) * (y + A) * (y + B)) := by
      field_simp
      ring
    have hge : 0 ≤ (B - A) * (y - x) * (x * y - A * B) := by
      have h0 : 0 ≤ (B - A) * (y - x) * (x * y - A * B) /
          ((x + A) * (x + B) * (y + A) * (y + B)) := by rw [← hid]; linarith
      have hD : 0 < (x + A) * (x + B) * (y + A) * (y + B) := by positivity
      exact (div_nonneg_iff.mp h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hD)
    rcases lt_trichotomy B A with hBA | hBA | hBA
    · have := hlo T hTsupp hiT hBA
      rw [div_lt_iff₀ hx0] at this
      have hneg : (B - A) * (y - x) * (x * y - A * B) < 0 := by
        have : 0 < (y - x) * (x * y - A * B) := mul_pos (by linarith) (by linarith)
        have h3 : (B - A) * ((y - x) * (x * y - A * B)) < 0 := mul_neg_of_neg_of_pos (by linarith) this
        linarith [mul_assoc (B - A) (y - x) (x * y - A * B)]
      linarith
    · exact htie T hTsupp hiT hTS hBA
    · have := hhi T hTsupp hiT hBA
      rw [lt_div_iff₀ hx0] at this
      have hneg : (B - A) * (y - x) * (x * y - A * B) < 0 := by
        have h3 : 0 < (B - A) * (y - x) := mul_pos (by linarith) (by linarith)
        exact mul_neg_of_pos_of_neg h3 (by linarith)
      linarith
  · simp only [choiceProb, hiT, if_false, sub_zero] at key
    have hxA : 0 < x + A := by linarith
    have hyA : 0 < (y : ℝ) + A := by linarith
    rw [div_le_div_iff₀ hyA hxA] at key
    nlinarith
