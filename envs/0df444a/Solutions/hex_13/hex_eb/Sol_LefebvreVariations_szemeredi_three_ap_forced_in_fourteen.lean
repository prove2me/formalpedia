-- Prove2me | solution 1 for LefebvreVariations.szemeredi_three_ap_forced_in_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:02:07.091439+00:00
-- url     : https://prove2.me/submissions/4e217501-867a-45ad-8e9d-43636768fd29

import Mathlib

/-- `r₃(7) = 4`: five elements of `{0,…,6}` always contain a 3-term progression -/
lemma ap7 : ∀ S : Finset (Fin 7), 5 ≤ S.card →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x.val + z.val = 2 * y.val := by
  decide +kernel

theorem solution (A : Finset (Fin 14)) (hA : 9 ≤ A.card) :
    ∃ (a d : ℕ) (_ : 1 ≤ d) (_ : a + 2 * d < 14),
      ∀ j : Fin 3,
        ∃ hlt : a + j.val * d < 14, ⟨a + j.val * d, hlt⟩ ∈ A := by
  set L := Finset.univ.filter (fun i : Fin 7 => Fin.castLE (by norm_num) i ∈ A)
  set R := Finset.univ.filter (fun i : Fin 7 => Fin.natAdd 7 i ∈ A)
  have hsub : A ⊆ L.image (Fin.castLE (by norm_num)) ∪ R.image (Fin.natAdd 7) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h7 : x.val < 7
    · left; refine ⟨⟨x.val, h7⟩, ?_, by ext; simp⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hx using 1; ext; simp
    · right; refine ⟨⟨x.val - 7, by omega⟩, ?_, by ext; simp; omega⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hx using 1; ext; simp; omega
  have hcard : A.card ≤ L.card + R.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
  -- from an AP in a half, build the progression
  have build : ∀ (off : ℕ) (hoff : off ≤ 7) (S : Finset (Fin 7)),
      (∀ i ∈ S, (⟨off + i.val, by omega⟩ : Fin 14) ∈ A) → 5 ≤ S.card →
      ∃ (a d : ℕ) (_ : 1 ≤ d) (_ : a + 2 * d < 14),
        ∀ j : Fin 3, ∃ hlt : a + j.val * d < 14, ⟨a + j.val * d, hlt⟩ ∈ A := by
    intro off hoff S hS hc
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hsum⟩ := ap7 S hc
    have hxy' : x.val < y.val := hxy
    have hyz' : y.val < z.val := hyz
    have hz7 := z.isLt
    refine ⟨off + x.val, y.val - x.val, by omega, by omega, ?_⟩
    intro j
    fin_cases j
    · exact ⟨by simp; omega, by simpa using hS x hx⟩
    · refine ⟨by simp; omega, ?_⟩
      have := hS y hy
      convert this using 2; simp; omega
    · refine ⟨by simp; omega, ?_⟩
      have := hS z hz
      convert this using 2; simp; omega
  rcases (show 5 ≤ L.card ∨ 5 ≤ R.card by omega) with h | h
  · exact build 0 (by norm_num) L (fun i hi => by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      convert hi using 1; ext; simp) h
  · exact build 7 le_rfl R (fun i hi => by
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      convert hi using 1; ext; simp; omega) h
