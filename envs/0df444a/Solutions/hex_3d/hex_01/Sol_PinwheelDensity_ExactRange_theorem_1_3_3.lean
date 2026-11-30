-- Prove2me | solution 3 for PinwheelDensity.ExactRange.theorem_1_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:53.370141+00:00
-- url     : https://prove2.me/submissions/8c34a7ae-6a06-4bf6-9c5e-e4d7ff44d4e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ec.hex_7b.Thm_PinwheelDensity_ExactRange_Cover_threshold_of_guarantee
import Theorems.hex_a4.hex_6b.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers_FB
import Theorems.hex_bb.hex_e8.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D1
import Theorems.hex_03.hex_ca.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D2
import Theorems.hex_0a.hex_1f.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D3
import Theorems.hex_c7.hex_e5.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D4
import Theorems.hex_3e.hex_09.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D5
import Theorems.hex_3a.hex_78.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D6
import Theorems.hex_a3.hex_08.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D7b
import Theorems.hex_d0.hex_69.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D8
import Theorems.hex_2a.hex_db.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9
import Theorems.hex_27.hex_19.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9s0
import Theorems.hex_23.hex_c0.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I1
import Theorems.hex_88.hex_1e.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI2
import Theorems.hex_ce.hex_98.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI3
import Theorems.hex_c1.hex_57.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI4
import Theorems.hex_36.hex_34.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI5
import Theorems.hex_b1.hex_22.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI6
import Theorems.hex_b7.hex_e4.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI7
import Theorems.hex_81.hex_44.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI8
import Theorems.hex_c4.hex_aa.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI9
import Theorems.hex_78.hex_53.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI10
import Theorems.hex_98.hex_9c.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB0
import Theorems.hex_2a.hex_79.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB1
import Theorems.hex_8f.hex_00.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB2
import Theorems.hex_81.hex_73.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB3
import Theorems.hex_35.hex_84.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB4
import Theorems.hex_5f.hex_4d.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB5
import Theorems.hex_af.hex_eb.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB6
import Theorems.hex_2b.hex_6a.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB7

set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover.FinB

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover

theorem inRegion_full' (n a b : ℕ) (d : List ℚ) (hl : d.length = n)
    (hd : ∀ x ∈ d, 0 < x ∧ x ≤ (a : ℚ) / b) : InRegion (fullR n a b) d := by
  unfold InRegion fullR
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl], ?_⟩
  intro i h1 h2
  simp only [List.get_eq_getElem, List.getElem_replicate]
  have hx := hd d[i] (List.getElem_mem h2)
  refine ⟨?_, ?_⟩
  · unfold QB.Lo; simp only [if_true]; simpa using hx.1
  · unfold QB.Up; simp only [Bool.false_eq_true, if_false]; exact hx.2

theorem inRegion_slice (n a b : ℕ) (lo hi : QB) (L : List ℚ) (hl : L.length = n + 1)
    (hL : ∀ x ∈ L, 0 < x ∧ x ≤ (a : ℚ) / b) (h0 : QB.Lo lo (L.headD 0) ∧ QB.Up hi (L.headD 0)) :
    InRegion ((lo, hi) :: fullR n a b) L := by
  cases L with
  | nil => simp at hl
  | cons x L' =>
    simp only [List.headD_cons] at h0
    refine List.Forall₂.cons h0 (inRegion_full' n a b L' (by simpa using hl) ?_)
    intro y hy; exact hL y (by simp [hy])

theorem recip_recip (L : List ℚ) : ((L.map fun x => 1 / x).map fun x => 1 / x) = L := by
  simp [List.map_map]

theorem getD1_le (L : List ℚ) (hs : L.Pairwise (· ≥ ·)) : L.getD 1 0 ≤ L.headD 0 ∨ L.length < 2 := by
  rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
  · right; simp
  · right; simp
  · left
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.headD_cons]
    exact (List.pairwise_cons.1 hs).1 b (by simp)

theorem hF : ∀ L : List ℚ, L.length = 9 → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / ((5 : ℕ) : ℚ)) →
      (L.take (9 - 1)).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) →
      L.sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + L.getD 1 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x) := by
  intro L hl hs hL hp hh
  have hmem : Dom.Mem ⟨9, 13, 15, true⟩ L := ⟨hl, hs, fun x hx => (hL x hx).1, by simpa using hp⟩
  have hL' : ∀ x ∈ L, 0 < x ∧ x ≤ ((1 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by simpa using hL
  have hx0 : 0 < L.headD 0 ∧ L.headD 0 ≤ 1 / ((5 : ℕ) : ℚ) := by
    cases L with
    | nil => simp at hl
    | cons x t => simpa using hL x (by simp)
  have hh0 : L.sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + L.headD 0 / 2 := by
    rcases getD1_le L hs with h | h
    · linarith
    · omega
  have keyF : ∀ (lo hi : QB), QB.Lo lo (L.headD 0) → QB.Up hi (L.headD 0) →
      Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) +
        (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r) ⟨9, 13, 15, true⟩ ((lo, hi) :: fullR 8 1 5) →
      RatSchedulable (L.map fun x => 1 / x) := by
    intro lo hi h1 h2 hc
    have := hc L hmem (inRegion_slice 8 1 5 lo hi L hl hL' ⟨h1, h2⟩)
    beta_reduce at this
    rw [recip_recip] at this
    exact this hh0
  have keyG : ∀ (lo hi : QB), QB.Lo lo (L.headD 0) → QB.Up hi (L.headD 0) →
      Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) +
        (r.map fun x => 1 / x).getD 1 0 / 2 → RatSchedulable r) ⟨9, 13, 15, true⟩ ((lo, hi) :: fullR 8 1 5) →
      RatSchedulable (L.map fun x => 1 / x) := by
    intro lo hi h1 h2 hc
    have := hc L hmem (inRegion_slice 8 1 5 lo hi L hl hL' ⟨h1, h2⟩)
    beta_reduce at this
    rw [recip_recip] at this
    exact this hh
  set x := L.headD 0 with hxdef
  rcases le_or_gt x ((1 : ℚ) / 10) with hc0 | hc0
  · exact keyF ⟨0, 1, true⟩ ⟨1, 10, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9s0
  rcases le_or_gt x ((3 : ℚ) / 25) with hc1 | hc1
  · exact keyF ⟨1, 10, true⟩ ⟨3, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I1
  rcases le_or_gt x ((13 : ℚ) / 100) with hc2 | hc2
  · exact keyG ⟨3, 25, true⟩ ⟨13, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI2
  rcases le_or_gt x ((7 : ℚ) / 50) with hc3 | hc3
  · exact keyG ⟨13, 100, true⟩ ⟨7, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI3
  rcases le_or_gt x ((3 : ℚ) / 20) with hc4 | hc4
  · exact keyG ⟨7, 50, true⟩ ⟨3, 20, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI4
  rcases le_or_gt x ((4 : ℚ) / 25) with hc5 | hc5
  · exact keyG ⟨3, 20, true⟩ ⟨4, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI5
  rcases le_or_gt x ((17 : ℚ) / 100) with hc6 | hc6
  · exact keyG ⟨4, 25, true⟩ ⟨17, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI6
  rcases le_or_gt x ((9 : ℚ) / 50) with hc7 | hc7
  · exact keyG ⟨17, 100, true⟩ ⟨9, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI7
  rcases le_or_gt x ((19 : ℚ) / 100) with hc8 | hc8
  · exact keyG ⟨9, 50, true⟩ ⟨19, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI8
  rcases lt_or_ge x ((1 : ℚ) / 5) with hc9 | hc9
  · exact keyG ⟨19, 100, true⟩ ⟨1, 5, true⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI9
  exact keyG ⟨1, 5, false⟩ ⟨1, 5, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverG_m5F9bI10

theorem hB : ∀ d : List ℚ, d.length = 9 + 1 → d.Pairwise (· ≥ ·) → (∀ x ∈ d, 0 < x ∧ x ≤ 1 / ((5 : ℕ) : ℚ)) →
      (d.take 9).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) → d.headD 0 < 2 * d.getD (9 - 1) 0 →
      RatSchedulable (d.map fun x => 1 / x) := by
  intro d hl hs hL hp hb
  have hmem : Dom.Mem ⟨10, 13, 15, true⟩ d := ⟨hl, hs, fun x hx => (hL x hx).1, by simpa using hp⟩
  have hL' : ∀ x ∈ d, 0 < x ∧ x ≤ ((1 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by simpa using hL
  have hx0 : 0 < d.headD 0 ∧ d.headD 0 ≤ 1 / ((5 : ℕ) : ℚ) := by
    cases d with
    | nil => simp at hl
    | cons x t => simpa using hL x (by simp)
  have keyB : ∀ (lo hi : QB), QB.Lo lo (d.headD 0) → QB.Up hi (d.headD 0) →
      Covered (fun r : List ℚ => (r.map fun x => 1 / x).headD 0 < 2 * (r.map fun x => 1 / x).getD 8 0 →
        RatSchedulable r) ⟨10, 13, 15, true⟩ ((lo, hi) :: fullR 9 1 5) →
      RatSchedulable (d.map fun x => 1 / x) := by
    intro lo hi h1 h2 hc
    have := hc d hmem (inRegion_slice 9 1 5 lo hi d hl hL' ⟨h1, h2⟩)
    beta_reduce at this
    rw [recip_recip] at this
    exact this hb
  set x := d.headD 0 with hxdef
  rcases le_or_gt x ((1 : ℚ) / 10) with hc0 | hc0
  · exact keyB ⟨0, 1, true⟩ ⟨1, 10, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB0
  rcases le_or_gt x ((3 : ℚ) / 25) with hc1 | hc1
  · exact keyB ⟨1, 10, true⟩ ⟨3, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB1
  rcases le_or_gt x ((13 : ℚ) / 100) with hc2 | hc2
  · exact keyB ⟨3, 25, true⟩ ⟨13, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB2
  rcases le_or_gt x ((7 : ℚ) / 50) with hc3 | hc3
  · exact keyB ⟨13, 100, true⟩ ⟨7, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB3
  rcases le_or_gt x ((29 : ℚ) / 200) with hc4 | hc4
  · exact keyB ⟨7, 50, true⟩ ⟨29, 200, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB4
  rcases le_or_gt x ((3 : ℚ) / 20) with hc5 | hc5
  · exact keyB ⟨29, 200, true⟩ ⟨3, 20, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB5
  rcases le_or_gt x ((4 : ℚ) / 25) with hc6 | hc6
  · exact keyB ⟨3, 20, true⟩ ⟨4, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB6
  exact keyB ⟨4, 25, true⟩ ⟨1, 5, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverB_m5PB7

theorem guarantee : Guarantee 5 (13 / 15) := by
  have h := guarantee_of_covers_FB 5 13 15 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n h1 h2
      interval_cases n
      · exact cover_m5D1
      · exact cover_m5D2
      · exact cover_m5D3
      · exact cover_m5D4
      · exact cover_m5D5
      · exact cover_m5D6
      · exact cover_m5D7b
      · exact cover_m5D8
      · exact cover_m5D9
    ) hF hB
  have e : ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) = 13 / 15 := by norm_num
  rw [e] at h
  exact h

end PinwheelDensity.ExactRange.Cover.FinB

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Guarantee 5 (13 / 15) ∧ G 5 = 13 / 15 ∧ IsGreatest (ThresholdSet 5) (13 / 15) := by
  have hG := FinB.guarantee
  have hc : c 5 = 13 / 15 := by unfold c; norm_num
  have hG' : Guarantee 5 (c 5) := by rw [hc]; exact hG
  obtain ⟨h1, h2⟩ := threshold_of_guarantee 5 (by norm_num) hG'
  rw [hc] at h1 h2
  refine ⟨hG, ?_, ?_⟩
  · rw [h1]; push_cast; ring
  · convert h2 using 1; push_cast; ring
