-- Prove2me | solution 1 for PetzMix.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:32:52.664595+00:00
-- url     : https://prove2.me/submissions/a1f4a9e3-fb1a-47f7-a3e6-b43dc6a4544a

import Mathlib
import Definitions.hex_bf.hex_62.Def_PetzMix_HasExtInfluence

open scoped Matrix ComplexOrder ENNReal

namespace PetzMix

open QDSGibbs

theorem p33_mod2 (x n : ℕ) (h : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem p33_mem {n ℓ : ℕ} (hℓn : ℓ < n) (i s : Fin n) :
    i ∈ cycBlock ℓ s ↔ (i.val + n - s.val) % n < ℓ := by
  have hi := i.isLt; have hs := s.isLt
  simp only [cycBlock, seg, Finset.mem_image, Finset.mem_Ico, cyc, Fin.ext_iff]
  have hk := p33_mod2 (i.val + n - s.val) n (by omega)
  constructor
  · rintro ⟨t, ⟨-, ht⟩, he⟩
    have := p33_mod2 (s.val + t) n (by omega)
    split_ifs at hk this <;> omega
  · intro h
    refine ⟨(i.val + n - s.val) % n, ⟨Nat.zero_le _, h⟩, ?_⟩
    have := p33_mod2 (s.val + (i.val + n - s.val) % n) n (by omega)
    split_ifs at hk this <;> omega

theorem p33_dist {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) (i s : Fin n) (hi : i ∉ cycBlock ℓ s) :
    setDist i (cycBlock ℓ s) =
      min ((i.val + n - s.val) % n - ℓ + 1) (n - (i.val + n - s.val) % n) := by
  have hk := (p33_mem hℓn i s).not.mp hi
  have hiv := i.isLt; have hsv := s.isLt
  set k := (i.val + n - s.val) % n with hkdef
  have hk' : k = if i.val + n - s.val < n then i.val + n - s.val else i.val + n - s.val - n :=
    p33_mod2 _ _ (by omega)
  have val : ∀ t, t < ℓ → cycDist i (cyc s t) = min (n - k + t) (k - t) := by
    intro t ht
    simp only [cycDist, cyc]
    rw [p33_mod2 (s.val + t) n (by omega)]
    split_ifs with h1
    · rw [p33_mod2 _ _ (by omega), p33_mod2 (i.val + n - (s.val + t)) _ (by omega)]
      split_ifs at hk' ⊢ <;> omega
    · rw [p33_mod2 _ _ (by omega), p33_mod2 (i.val + n - (s.val + t - n)) _ (by omega)]
      split_ifs at hk' ⊢ <;> omega
  have memc : ∀ t, t < ℓ → cyc s t ∈ cycBlock ℓ s := fun t ht => by
    simp only [cycBlock, seg, Finset.mem_image, Finset.mem_Ico]
    exact ⟨t, ⟨Nat.zero_le _, ht⟩, rfl⟩
  unfold setDist
  apply le_antisymm
  · rcases le_total (k - ℓ + 1) (n - k) with h | h
    · rw [min_eq_left h]
      have := Nat.sInf_le (s := cycDist i '' ((cycBlock ℓ s : Finset (Fin n)) : Set (Fin n)))
        ⟨cyc s (ℓ - 1), memc _ (by omega), rfl⟩
      rw [val _ (by omega)] at this; omega
    · rw [min_eq_right h]
      have := Nat.sInf_le (s := cycDist i '' ((cycBlock ℓ s : Finset (Fin n)) : Set (Fin n)))
        ⟨cyc s 0, memc _ (by omega), rfl⟩
      rw [val _ (by omega)] at this; omega
  · refine le_csInf ⟨cycDist i (cyc s 0), cyc s 0, memc _ (by omega), rfl⟩ ?_
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe, cycBlock, seg, Finset.mem_image, Finset.mem_Ico] at hj
    obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hj
    rw [val t ht]; omega

theorem p33_inj {n : ℕ} (i : Fin n) :
    Function.Injective (fun s : Fin n => (i.val + n - s.val) % n) := by
  intro a b h
  have := i.isLt; have := a.isLt; have := b.isLt
  simp only at h
  rw [p33_mod2 _ _ (by omega), p33_mod2 (i.val + n - b.val) _ (by omega)] at h
  apply Fin.ext
  split_ifs at h <;> omega

end PetzMix

open PetzMix QDSGibbs in
theorem solution (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) (i : Fin n) :
    (Finset.univ.filter (fun s : Fin n => i ∈ cycBlock ℓ s)).card = ℓ ∧
    (∀ r : ℕ, 1 ≤ r →
      (Finset.univ.filter (fun s : Fin n => i ∉ cycBlock ℓ s ∧ setDist i (cycBlock ℓ s) = r)).card ≤ 2) ∧
    (∀ η : ℕ → ℝ, (∀ r, 0 ≤ η r) → Summable (fun r => η (r + 1)) →
      ∑ s ∈ Finset.univ.filter (fun s : Fin n => i ∉ cycBlock ℓ s), η (setDist i (cycBlock ℓ s)) ≤
        aEta η) := by
  set f : Fin n → ℕ := fun s => (i.val + n - s.val) % n with hf
  have finj : Function.Injective f := p33_inj i
  have fimg : Finset.univ.image f = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · rw [Finset.card_image_of_injective _ finj]; simp
  refine ⟨?_, ?_, ?_⟩
  · have : (Finset.univ.filter (fun s : Fin n => i ∈ cycBlock ℓ s)).image f = Finset.range ℓ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact (p33_mem hℓn i s).mp hs
      · intro hx
        have : x ∈ Finset.univ.image f := by rw [fimg]; exact Finset.mem_range.mpr (by omega)
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp this
        exact ⟨s, (p33_mem hℓn i s).mpr hx, rfl⟩
    rw [← Finset.card_image_of_injective _ finj, this, Finset.card_range]
  · intro r hr
    calc _ ≤ ({r + ℓ - 1, n - r} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn f _ finj.injOn
          intro s hs
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs
          obtain ⟨hs1, hs2⟩ := hs
          rw [p33_dist hℓ hℓn i s hs1] at hs2
          have := (p33_mem hℓn i s).not.mp hs1
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, hf]
          omega
      _ ≤ 2 := Finset.card_le_two
  · intro η hη hs
    set g : ℕ → ℝ := fun k => η (k - ℓ + 1) + η (n - k)
    calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin n => i ∉ cycBlock ℓ s), g (f s) := by
          apply Finset.sum_le_sum
          intro s hs'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
          rw [p33_dist hℓ hℓn i s hs']
          rcases le_total (f s - ℓ + 1) (n - f s) with h | h
          · rw [min_eq_left h]; linarith [hη (n - f s)]
          · rw [min_eq_right h]; linarith [hη (f s - ℓ + 1)]
      _ = ∑ k ∈ (Finset.univ.filter (fun s : Fin n => i ∉ cycBlock ℓ s)).image f, g k :=
          (Finset.sum_image (fun a _ b _ h => finj h)).symm
      _ ≤ ∑ k ∈ Finset.Ico ℓ n, g k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
            have : ¬ f s < ℓ := (p33_mem hℓn i s).not.mp hs'
            exact Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ (by omega)⟩
          · intro k _ _; exact add_nonneg (hη _) (hη _)
      _ = ∑ m ∈ Finset.range (n - ℓ), η (m + 1) + ∑ m ∈ Finset.range (n - ℓ), η (m + 1) := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib]
          congr 1
          · apply Finset.sum_congr rfl; intro m _; congr 1; omega
          · rw [← Finset.sum_range_reflect]
            apply Finset.sum_congr rfl; intro m hm
            rw [Finset.mem_range] at hm; congr 1; omega
      _ ≤ aEta η := by
          unfold aEta
          have := hs.sum_le_tsum (Finset.range (n - ℓ)) (fun m _ => hη (m + 1))
          linarith
