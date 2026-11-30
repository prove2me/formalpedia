-- Prove2me | solution 2 for PinwheelDensity.ExactRange.theorem_1_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:42:57.534559+00:00
-- url     : https://prove2.me/submissions/ecd9b68f-e37b-4a9f-92af-4bda757d069e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ec.hex_7b.Thm_PinwheelDensity_ExactRange_Cover_threshold_of_guarantee
import Theorems.hex_c1.hex_94.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers_F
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
import Theorems.hex_c8.hex_de.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I2
import Theorems.hex_f2.hex_0a.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I3
import Theorems.hex_2f.hex_8d.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I4
import Theorems.hex_4c.hex_c4.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I5
import Theorems.hex_b4.hex_b5.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I6
import Theorems.hex_09.hex_c6.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I7
import Theorems.hex_77.hex_ae.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I8
import Theorems.hex_cc.hex_9d.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I9
import Theorems.hex_a2.hex_18.Thm_PinwheelDensity_ExactRange_Cover_coverF_m5F9I10

set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover.Fin5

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

theorem hF : ∀ L : List ℚ, L.length = 9 → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / ((5 : ℕ) : ℚ)) →
      (L.take (9 - 1)).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) →
      L.sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + L.headD 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x) := by
  intro L hl hs hL hp hh
  have hmem : Dom.Mem ⟨9, 13, 15, true⟩ L := ⟨hl, hs, fun x hx => (hL x hx).1, by simpa using hp⟩
  have hL' : ∀ x ∈ L, 0 < x ∧ x ≤ ((1 : ℕ) : ℚ) / ((5 : ℕ) : ℚ) := by simpa using hL
  have hx0 : 0 < L.headD 0 ∧ L.headD 0 ≤ 1 / ((5 : ℕ) : ℚ) := by
    cases L with
    | nil => simp at hl
    | cons x t => simpa using hL x (by simp)
  have key : ∀ (lo hi : QB), QB.Lo lo (L.headD 0) → QB.Up hi (L.headD 0) →
      Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) +
        (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r) ⟨9, 13, 15, true⟩ ((lo, hi) :: fullR 8 1 5) →
      RatSchedulable (L.map fun x => 1 / x) := by
    intro lo hi h1 h2 hc
    have := hc L hmem (inRegion_slice 8 1 5 lo hi L hl hL' ⟨h1, h2⟩)
    beta_reduce at this
    rw [recip_recip] at this
    exact this hh
  set x := L.headD 0 with hxdef
  rcases le_or_gt x ((1 : ℚ) / 10) with hc0 | hc0
  · exact key ⟨0, 1, true⟩ ⟨1, 10, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9s0
  rcases le_or_gt x ((3 : ℚ) / 25) with hc1 | hc1
  · exact key ⟨1, 10, true⟩ ⟨3, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I1
  rcases le_or_gt x ((13 : ℚ) / 100) with hc2 | hc2
  · exact key ⟨3, 25, true⟩ ⟨13, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I2
  rcases le_or_gt x ((7 : ℚ) / 50) with hc3 | hc3
  · exact key ⟨13, 100, true⟩ ⟨7, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I3
  rcases le_or_gt x ((3 : ℚ) / 20) with hc4 | hc4
  · exact key ⟨7, 50, true⟩ ⟨3, 20, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I4
  rcases le_or_gt x ((4 : ℚ) / 25) with hc5 | hc5
  · exact key ⟨3, 20, true⟩ ⟨4, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I5
  rcases le_or_gt x ((17 : ℚ) / 100) with hc6 | hc6
  · exact key ⟨4, 25, true⟩ ⟨17, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I6
  rcases le_or_gt x ((9 : ℚ) / 50) with hc7 | hc7
  · exact key ⟨17, 100, true⟩ ⟨9, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I7
  rcases le_or_gt x ((19 : ℚ) / 100) with hc8 | hc8
  · exact key ⟨9, 50, true⟩ ⟨19, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I8
  rcases lt_or_ge x ((1 : ℚ) / 5) with hc9 | hc9
  · exact key ⟨19, 100, true⟩ ⟨1, 5, true⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I9
  exact key ⟨1, 5, false⟩ ⟨1, 5, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m5F9I10

theorem guarantee : Guarantee 5 (13 / 15) := by
  have h := guarantee_of_covers_F 5 13 15 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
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
    ) hF
  have e : ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) = 13 / 15 := by norm_num
  rw [e] at h
  exact h

end PinwheelDensity.ExactRange.Cover.Fin5

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Guarantee 5 (13 / 15) ∧ G 5 = 13 / 15 ∧ IsGreatest (ThresholdSet 5) (13 / 15) := by
  have hG := Fin5.guarantee
  have hc : c 5 = 13 / 15 := by unfold c; norm_num
  have hG' : Guarantee 5 (c 5) := by rw [hc]; exact hG
  obtain ⟨h1, h2⟩ := threshold_of_guarantee 5 (by norm_num) hG'
  rw [hc] at h1 h2
  refine ⟨hG, ?_, ?_⟩
  · rw [h1]; push_cast; ring
  · convert h2 using 1; push_cast; ring
