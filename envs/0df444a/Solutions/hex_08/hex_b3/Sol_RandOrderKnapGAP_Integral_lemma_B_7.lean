-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.lemma_B_7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:11:21.465289+00:00
-- url     : https://prove2.me/submissions/e1a078fd-bff1-406d-82b0-671e7cbb6340

import Definitions.hex_78.hex_3c.Def_RandOrderKnapGAP_Integral_Constants
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open RandOrderKnapGAP.Integral

private theorem add_item (δ C x : ℝ) (hd : 0 < δ) (hx : 0 ≤ x) (hxd : x ≤ δ) :
    Jbound δ C + x ^ 2 ≤ Jbound δ (C + x) := by
  let m := ⌊C / δ⌋
  let t := C - (m : ℝ) * δ
  have hlo := (le_div_iff₀ hd).mp (Int.floor_le (C / δ))
  have hhi := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (C / δ))
  change (m : ℝ) * δ ≤ C at hlo
  change C < ((m : ℝ) + 1) * δ at hhi
  have ht : 0 ≤ t := sub_nonneg.mpr hlo
  have htd : t < δ := by dsimp [t]; linarith
  change (m : ℝ) * δ ^ 2 + t ^ 2 + x ^ 2 ≤ _
  unfold Jbound
  by_cases h : t + x < δ
  · have hf : ⌊(C + x) / δ⌋ = m := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hd).mpr; linarith
      · apply (div_lt_iff₀ hd).mpr; dsimp [t] at h; linarith
    rw [hf, show C + x - (m : ℝ) * δ = t + x by dsimp [t]; ring]
    nlinarith [mul_nonneg ht hx]
  · have hf : ⌊(C + x) / δ⌋ = m + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hd).mpr; dsimp [t] at h; linarith
      · apply (div_lt_iff₀ hd).mpr; linarith
    rw [hf]
    push_cast
    rw [show C + x - ((m : ℝ) + 1) * δ = t + x - δ by dsimp [t]; ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr htd.le) (sub_nonneg.mpr hxd)]

private theorem packed_sum (r m : ℕ) (u v : ℝ) (hm : m ≤ r) (hv : v ≠ 0 → m < r) :
    (∑ j : Fin r, if j.val < m then u else if j.val = m then v else 0) = m * u + v := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then u else if j = m then v else 0)]
  let f := fun j : ℕ => if j < m then u else if j = m then v else 0
  have hpre : ∑ j ∈ Finset.range m, f j = m * u := by
    calc
      _ = ∑ _j ∈ Finset.range m, u := Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
      _ = _ := by simp
  change ∑ j ∈ Finset.range r, f j = _
  rcases hm.eq_or_lt with he | hl
  · subst r
    have hz : v = 0 := by by_contra hn; exact (Nat.lt_irrefl m) (hv hn)
    simpa [hz] using hpre
  · have hs : ∑ j ∈ Finset.range (m + 1), f j = m * u + v := by
      rw [Finset.sum_range_succ, hpre]; simp [f]
    rw [← hs]
    symm
    apply Finset.sum_subset (Finset.range_mono hl)
    intro j _ hj
    have hlt : m < j := by simp only [Finset.mem_range] at hj; omega
    simp [f, hlt.not_gt, hlt.ne']

theorem solution (δ : ℝ) (hδ : 0 < δ) :
    (∀ (r : ℕ) (a : Fin r → ℝ) (C : ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ δ) → ∑ j, a j = C →
      ∑ j, a j ^ 2 ≤ Jbound δ C) ∧
    (∀ (C : ℝ), 0 ≤ C → ∀ r : ℕ, ⌊C / δ⌋₊ ≤ r → (C ≠ (⌊C / δ⌋₊ : ℝ) * δ → ⌊C / δ⌋₊ + 1 ≤ r) →
      let a : Fin r → ℝ := fun j =>
        if j.val < ⌊C / δ⌋₊ then δ
        else if j.val = ⌊C / δ⌋₊ then C - (⌊C / δ⌋₊ : ℝ) * δ else 0
      (∀ j, 0 ≤ a j ∧ a j ≤ δ) ∧ ∑ j, a j = C ∧ ∑ j, a j ^ 2 = Jbound δ C) := by
  constructor
  · intro r a C ha hC
    subst C
    have bound (s : Finset (Fin r)) : ∑ j ∈ s, a j ^ 2 ≤ Jbound δ (∑ j ∈ s, a j) := by
      induction s using Finset.induction_on with
      | empty => simp [Jbound]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (a i), add_comm (a i ^ 2)]
        exact (add_le_add ih (le_refl _)).trans (add_item δ _ (a i) hδ (ha i).1 (ha i).2)
    exact bound Finset.univ
  · intro C hC r hm hslot
    let m := ⌊C / δ⌋₊
    let t := C - (m : ℝ) * δ
    have hq := div_nonneg hC hδ.le
    have h0 : 0 ≤ t := sub_nonneg.mpr ((le_div_iff₀ hδ).mp (Nat.floor_le hq))
    have h1 := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (C / δ))
    have ht : t ≤ δ := by change C < ((m : ℝ) + 1) * δ at h1; dsimp [t]; linarith
    have hs : t ≠ 0 → m < r := fun hn => hslot (sub_ne_zero.mp hn)
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro j
      split
      · exact ⟨hδ.le, le_rfl⟩
      · split
        · exact ⟨h0, ht⟩
        · exact ⟨le_rfl, hδ.le⟩
    · rw [packed_sum r m δ t hm hs]; dsimp [t]; ring
    · simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [packed_sum r m (δ ^ 2) (t ^ 2) hm (fun hn => hs (fun he => hn (by simp [he])))]
      unfold Jbound
      rw [← natCast_floor_eq_intCast_floor hq]
