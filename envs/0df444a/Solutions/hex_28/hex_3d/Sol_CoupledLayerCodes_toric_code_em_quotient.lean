-- Prove2me | solution 1 for CoupledLayerCodes.toric_code_em_quotient
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:21:58.220358+00:00
-- url     : https://prove2.me/submissions/c08dba23-472a-4dcb-810d-5cb4db5c7534

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

open Classical
open CoupledLayerCodes

private lemma zmod2_int_even (n : ℤ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast
  exact even_iff_two_dvd.symm

private lemma zmod2_int_odd (n : ℤ) : (n : ZMod 2) ≠ 0 ↔ Odd n := by
  rw [ne_eq, zmod2_int_even, Int.not_even_iff_odd]

private lemma my_even_sub_one {n : ℤ} (h : Even n) : Odd (n - 1) := by
  rcases h with ⟨r, rfl⟩; exact ⟨r - 1, by ring⟩

private lemma my_odd_sub_one {n : ℤ} (h : Odd n) : Even (n - 1) := by
  rcases h with ⟨r, rfl⟩; exact ⟨r, by ring⟩

private lemma emCliff_zpar_even (g : Multiplicative ℤ) (hg : Even (Multiplicative.toAdd g)) :
    emCliff zpar g = LinearEquiv.refl (ZMod 2) Pauli1 := by
  have h1 : Multiplicative.toAdd (zpar g) = ((Multiplicative.toAdd g : ℤ) : ZMod 2) := rfl
  have h2 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) = 0 := (zmod2_int_even _).mpr hg
  simp only [emCliff, hadPow, h1, h2, ↓reduceIte]

private lemma emCliff_zpar_odd (g : Multiplicative ℤ) (hg : Odd (Multiplicative.toAdd g)) :
    emCliff zpar g = hadamard := by
  have h1 : Multiplicative.toAdd (zpar g) = ((Multiplicative.toAdd g : ℤ) : ZMod 2) := rfl
  have h2 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) ≠ 0 := (zmod2_int_odd _).mpr hg
  simp only [emCliff, hadPow, h1, h2, ↓reduceIte]

private lemma horiz_ite (c q : ℤ × ℤ) :
    (if (c.1 + 1, c.2) = q then (1 : ZMod 2) else 0) + (if (c.1 - 1, c.2) = q then 1 else 0) =
      if q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1) then 1 else 0 := by
  by_cases h1 : (c.1 + 1, c.2) = q <;> by_cases h2 : (c.1 - 1, c.2) = q
  · exfalso; simp only [Prod.ext_iff] at h1 h2; omega
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_pos]; simp only [Prod.ext_iff] at h1; exact ⟨h1.2.symm, Or.inl h1.1.symm⟩
  · simp only [h1, h2, ↓reduceIte, zero_add]
    rw [if_pos]; simp only [Prod.ext_iff] at h2; exact ⟨h2.2.symm, Or.inr h2.1.symm⟩
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_neg]; rintro ⟨hy, hx | hx⟩
    · apply h1; ext <;> omega
    · apply h2; ext <;> omega

private lemma vert_ite (c q : ℤ × ℤ) :
    (if (c.1, c.2 + 1) = q then (1 : ZMod 2) else 0) + (if (c.1, c.2 - 1) = q then 1 else 0) =
      if q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1) then 1 else 0 := by
  by_cases h1 : (c.1, c.2 + 1) = q <;> by_cases h2 : (c.1, c.2 - 1) = q
  · exfalso; simp only [Prod.ext_iff] at h1 h2; omega
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_pos]; simp only [Prod.ext_iff] at h1; exact ⟨h1.1.symm, Or.inl h1.2.symm⟩
  · simp only [h1, h2, ↓reduceIte, zero_add]
    rw [if_pos]; simp only [Prod.ext_iff] at h2; exact ⟨h2.1.symm, Or.inr h2.2.symm⟩
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_neg]; rintro ⟨hx, hy | hy⟩
    · apply h1; ext <;> omega
    · apply h2; ext <;> omega

private lemma nbrs_apply (p q : ℤ × ℤ) :
    nbrs p q =
      (if q.2 = p.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) then 1 else 0) +
      (if q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1) then 1 else 0) := by
  simp only [nbrs, Finsupp.add_apply, Finsupp.single_apply]
  rw [add_assoc ((if (p.1 + 1, p.2) = q then (1 : ZMod 2) else 0) + _), horiz_ite, vert_ite]

private lemma toric_cob_formula (c q : ℤ × ℤ) :
    toricCode.cob c q =
      (if Even c.1 ∧ q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1) then 1 else 0) +
      (if Even c.2 ∧ q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1) then 1 else 0) := by
  simp only [toricCode]
  rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
  · simp only [h1, h2, and_self, ↓reduceIte, true_and, nbrs_apply]
  · simp only [h1, h2, Int.not_even_iff_odd.mpr h2, Int.not_odd_iff_even.mpr h1,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, add_zero]
    exact horiz_ite c q
  · simp only [h1, h2, Int.not_even_iff_odd.mpr h1, Int.not_odd_iff_even.mpr h2,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, zero_add]
    exact vert_ite c q
  · simp only [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr h2,
      false_and, and_false, ↓reduceIte, Finsupp.zero_apply, add_zero]

private lemma toric_bd_formula (c q : ℤ × ℤ) :
    toricCode.bd c q =
      (if Odd c.1 ∧ q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1) then 1 else 0) +
      (if Odd c.2 ∧ q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1) then 1 else 0) := by
  simp only [toricCode]
  rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
  · simp only [Int.not_odd_iff_even.mpr h1, Int.not_odd_iff_even.mpr h2,
      false_and, and_false, ↓reduceIte, Finsupp.zero_apply, add_zero]
  · simp only [h1, h2, Int.not_odd_iff_even.mpr h1, Int.not_even_iff_odd.mpr h2,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, zero_add]
    exact vert_ite c q
  · simp only [h1, h2, Int.not_odd_iff_even.mpr h2, Int.not_even_iff_odd.mpr h1,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, add_zero]
    exact horiz_ite c q
  · simp only [h1, h2, and_self, ↓reduceIte, true_and, nbrs_apply]

private lemma tc_isValid : toricCode.IsValid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    simp only [toricCode]
    split_ifs <;> simp
  · intro c c'
    rw [toric_bd_formula, toric_cob_formula]
    have hH : (Odd c.1 ∧ c'.2 = c.2 ∧ (c'.1 = c.1 + 1 ∨ c'.1 = c.1 - 1)) ↔
        (Even c'.1 ∧ c.2 = c'.2 ∧ (c.1 = c'.1 + 1 ∨ c.1 = c'.1 - 1)) := by
      constructor
      · rintro ⟨hc, hy, hx | hx⟩
        · refine ⟨?_, hy.symm, Or.inr (by omega)⟩
          rw [hx]; exact hc.add_one
        · refine ⟨?_, hy.symm, Or.inl (by omega)⟩
          rw [hx]; exact my_odd_sub_one hc
      · rintro ⟨hc, hy, hx | hx⟩
        · refine ⟨?_, hy.symm, Or.inr (by omega)⟩
          rw [hx]; exact hc.add_one
        · refine ⟨?_, hy.symm, Or.inl (by omega)⟩
          rw [hx]; exact my_even_sub_one hc
    have hV : (Odd c.2 ∧ c'.1 = c.1 ∧ (c'.2 = c.2 + 1 ∨ c'.2 = c.2 - 1)) ↔
        (Even c'.2 ∧ c.1 = c'.1 ∧ (c.2 = c'.2 + 1 ∨ c.2 = c'.2 - 1)) := by
      constructor
      · rintro ⟨hc, hx, hy | hy⟩
        · refine ⟨?_, hx.symm, Or.inr (by omega)⟩
          rw [hy]; exact hc.add_one
        · refine ⟨?_, hx.symm, Or.inl (by omega)⟩
          rw [hy]; exact my_odd_sub_one hc
      · rintro ⟨hc, hx, hy | hy⟩
        · refine ⟨?_, hx.symm, Or.inr (by omega)⟩
          rw [hy]; exact hc.add_one
        · refine ⟨?_, hx.symm, Or.inl (by omega)⟩
          rw [hy]; exact my_even_sub_one hc
    simp only [hH, hV]
  · intro c c' hc
    rw [toric_cob_formula] at hc
    simp only [toricCode]
    rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
    · simp only [h1, h2, and_self, ↓reduceIte, true_and] at hc ⊢
      by_cases ha : c'.2 = c.2 ∧ (c'.1 = c.1 + 1 ∨ c'.1 = c.1 - 1)
      · rcases ha with ⟨hy, hx | hx⟩
        · have hc1 : Odd c'.1 := by rw [hx]; exact h1.add_one
          have hc2 : Even c'.2 := by rw [hy]; exact h2
          simp [Int.not_even_iff_odd.mpr hc1, hc2]
        · have hc1 : Odd c'.1 := by rw [hx]; exact my_even_sub_one h1
          have hc2 : Even c'.2 := by rw [hy]; exact h2
          simp [Int.not_even_iff_odd.mpr hc1, hc2]
      · by_cases hb : c'.1 = c.1 ∧ (c'.2 = c.2 + 1 ∨ c'.2 = c.2 - 1)
        · rcases hb with ⟨hx, hy | hy⟩
          · have hc1 : Even c'.1 := by rw [hx]; exact h1
            have hc2 : Odd c'.2 := by rw [hy]; exact h2.add_one
            simp [hc1, Int.not_even_iff_odd.mpr hc2]
          · have hc1 : Even c'.1 := by rw [hx]; exact h1
            have hc2 : Odd c'.2 := by rw [hy]; exact my_even_sub_one h2
            simp [hc1, Int.not_even_iff_odd.mpr hc2]
        · simp [ha, hb] at hc
    · simp only [h1, Int.not_even_iff_odd.mpr h2, false_and, ↓reduceIte, zero_add, true_and] at hc ⊢
      by_cases ha : c'.2 = c.2 ∧ (c'.1 = c.1 + 1 ∨ c'.1 = c.1 - 1)
      · rcases ha with ⟨hy, hx | hx⟩
        · have hc1 : Odd c'.1 := by rw [hx]; exact h1.add_one
          have hc2 : Odd c'.2 := by rw [hy]; exact h2
          simp [Int.not_even_iff_odd.mpr hc1, Int.not_even_iff_odd.mpr h2,
            Int.not_odd_iff_even.mpr h1, hc1, hc2]
        · have hc1 : Odd c'.1 := by rw [hx]; exact my_even_sub_one h1
          have hc2 : Odd c'.2 := by rw [hy]; exact h2
          simp [Int.not_even_iff_odd.mpr hc1, Int.not_even_iff_odd.mpr h2,
            Int.not_odd_iff_even.mpr h1, hc1, hc2]
      · simp [ha] at hc
    · simp only [Int.not_even_iff_odd.mpr h1, h2, false_and, ↓reduceIte, add_zero, true_and] at hc ⊢
      by_cases hb : c'.1 = c.1 ∧ (c'.2 = c.2 + 1 ∨ c'.2 = c.2 - 1)
      · rcases hb with ⟨hx, hy | hy⟩
        · have hc1 : Odd c'.1 := by rw [hx]; exact h1
          have hc2 : Odd c'.2 := by rw [hy]; exact h2.add_one
          simp [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr hc2,
            Int.not_odd_iff_even.mpr h2, hc1, hc2]
        · have hc1 : Odd c'.1 := by rw [hx]; exact h1
          have hc2 : Odd c'.2 := by rw [hy]; exact my_even_sub_one h2
          simp [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr hc2,
            Int.not_odd_iff_even.mpr h2, hc1, hc2]
      · simp [hb] at hc
    · simp [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr h2] at hc
  · intro c
    ext q
    simp only [lin]
    rcases Int.even_or_odd c.1 with h1 | h1 <;>
    rcases Int.even_or_odd c.2 with h2 | h2
    · have hcob : toricCode.cob c = nbrs c := by simp [toricCode, h1, h2]
      rw [hcob]
      simp only [nbrs, map_add, Finsupp.linearCombination_single, one_smul,
        Finsupp.add_apply, Finsupp.zero_apply, toric_cob_formula]
      have hE1 : Odd (c.1 + 1) := h1.add_one
      have hE2 : Odd (c.1 - 1) := my_even_sub_one h1
      have hE3 : Odd (c.2 + 1) := h2.add_one
      have hE4 : Odd (c.2 - 1) := my_even_sub_one h2
      simp only [Int.not_even_iff_odd.mpr hE1, Int.not_even_iff_odd.mpr hE2,
        Int.not_even_iff_odd.mpr hE3, Int.not_even_iff_odd.mpr hE4,
        h1, h2, false_and, ↓reduceIte, zero_add, add_zero, true_and]
      by_cases ha : q.1 = c.1 + 1 <;> by_cases hb : q.1 = c.1 - 1 <;>
      by_cases hc : q.2 = c.2 + 1 <;> by_cases hd : q.2 = c.2 - 1
      all_goals
        simp only [ha, hb, hc, hd, ↓reduceIte, or_true, or_false, true_or, false_or, and_true, and_false,
          show c.1 + 1 ≠ c.1 - 1 by omega, show c.1 - 1 ≠ c.1 + 1 by omega,
          show c.2 + 1 ≠ c.2 - 1 by omega, show c.2 - 1 ≠ c.2 + 1 by omega]
        first | (exfalso; omega) | decide
    · have hcob : toricCode.cob c = Finsupp.single (c.1 + 1, c.2) 1 + Finsupp.single (c.1 - 1, c.2) 1 := by
        simp [toricCode, h1, h2, Int.not_even_iff_odd.mpr h2, Int.not_odd_iff_even.mpr h1]
      rw [hcob]
      simp only [map_add, Finsupp.linearCombination_single, one_smul, Finsupp.add_apply,
        Finsupp.zero_apply, toric_cob_formula]
      have hE1 : Odd (c.1 + 1) := h1.add_one
      have hE2 : Odd (c.1 - 1) := my_even_sub_one h1
      simp [Int.not_even_iff_odd.mpr hE1, Int.not_even_iff_odd.mpr hE2,
        Int.not_even_iff_odd.mpr h2]
    · have hcob : toricCode.cob c = Finsupp.single (c.1, c.2 + 1) 1 + Finsupp.single (c.1, c.2 - 1) 1 := by
        simp [toricCode, h1, h2, Int.not_even_iff_odd.mpr h1, Int.not_odd_iff_even.mpr h2]
      rw [hcob]
      simp only [map_add, Finsupp.linearCombination_single, one_smul, Finsupp.add_apply,
        Finsupp.zero_apply, toric_cob_formula]
      have hE3 : Odd (c.2 + 1) := h2.add_one
      have hE4 : Odd (c.2 - 1) := my_even_sub_one h2
      simp [Int.not_even_iff_odd.mpr hE3, Int.not_even_iff_odd.mpr hE4,
        Int.not_even_iff_odd.mpr h1]
    · have hcob : toricCode.cob c = 0 := by
        simp [toricCode, Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr h2]
      rw [hcob]; simp

private lemma tc_isEmSymR : IsEmSymR toricCode tcAct zpar := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; simp [tcAct]
  · intro x g h; simp [tcAct]; omega
  · intro x g h
    simp only [tcAct, Prod.ext_iff] at h
    have hm : Multiplicative.toAdd g = 0 := by omega
    exact Multiplicative.toAdd.injective (by simpa using hm)
  · intro c g
    have hz : gpar zpar g = ((Multiplicative.toAdd g : ℤ) : ZMod 2) := rfl
    simp only [toricCode, tcAct, hz]
    rcases Int.even_or_odd (Multiplicative.toAdd g) with hg | hg
    · have hg0 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) = 0 := (zmod2_int_even _).mpr hg
      rw [if_pos hg0]
      rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
      · simp [h1.add hg, h2.sub hg, h1, h2]
      · simp [h1.add hg, h2.sub_even hg, h1, Int.not_even_iff_odd.mpr h2,
          Int.not_odd_iff_even.mpr h1, Int.not_odd_iff_even.mpr (h1.add hg),
          Int.not_even_iff_odd.mpr (h2.sub_even hg)]
      · simp [h1.add_even hg, h2.sub hg, h2, Int.not_even_iff_odd.mpr h1,
          Int.not_odd_iff_even.mpr h2, Int.not_odd_iff_even.mpr (h2.sub hg),
          Int.not_even_iff_odd.mpr (h1.add_even hg)]
      · simp [h1.add_even hg, h2.sub_even hg, Int.not_even_iff_odd.mpr h1,
          Int.not_even_iff_odd.mpr (h1.add_even hg),
          Int.not_even_iff_odd.mpr h2, Int.not_even_iff_odd.mpr (h2.sub_even hg)]
    · have hg1 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) ≠ 0 := (zmod2_int_odd _).mpr hg
      rw [if_neg hg1]
      rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
      · have h1' : Odd (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Odd (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp [h1, h2, h1', h2', Int.not_even_iff_odd.mpr h1', Int.not_even_iff_odd.mpr h2']
      · have h1' : Odd (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Even (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp [h1, Int.not_even_iff_odd.mpr h2, Int.not_odd_iff_even.mpr h1,
          h2', Int.not_even_iff_odd.mpr h1', Int.not_odd_iff_even.mpr h2']
      · have h1' : Even (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Odd (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp [Int.not_even_iff_odd.mpr h1, h2, Int.not_odd_iff_even.mpr h2,
          h1', Int.not_even_iff_odd.mpr h2', Int.not_odd_iff_even.mpr h1']
      · have h1' : Even (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Even (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp [Int.not_even_iff_odd.mpr h1, h1', h2', Int.not_even_iff_odd.mpr h2]
  · intro c g
    refine Finsupp.ext fun q => ?_
    simp only [CellCx.stab, toricCode, actR, permute, tcAct]
    have hinj : Function.Injective (fun x : ℤ × ℤ => (x.1 + Multiplicative.toAdd g, x.2 - Multiplicative.toAdd g)) := by
      intro a b hab
      simp only [Prod.ext_iff] at hab
      ext <;> omega
    have hnbr : nbrs (c.1 + Multiplicative.toAdd g, c.2 - Multiplicative.toAdd g) q =
        nbrs c (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g) := by
      simp only [nbrs_apply]
      have h1 : (q.2 = c.2 - Multiplicative.toAdd g ∧
          (q.1 = c.1 + Multiplicative.toAdd g + 1 ∨ q.1 = c.1 + Multiplicative.toAdd g - 1)) ↔
          (q.2 + Multiplicative.toAdd g = c.2 ∧
          (q.1 - Multiplicative.toAdd g = c.1 + 1 ∨ q.1 - Multiplicative.toAdd g = c.1 - 1)) := by
        constructor <;> rintro ⟨hy, hx | hx⟩ <;> refine ⟨by omega, ?_⟩ <;> [left; right; left; right] <;> omega
      have h2 : (q.1 = c.1 + Multiplicative.toAdd g ∧
          (q.2 = c.2 - Multiplicative.toAdd g + 1 ∨ q.2 = c.2 - Multiplicative.toAdd g - 1)) ↔
          (q.1 - Multiplicative.toAdd g = c.1 ∧
          (q.2 + Multiplicative.toAdd g = c.2 + 1 ∨ q.2 + Multiplicative.toAdd g = c.2 - 1)) := by
        constructor <;> rintro ⟨hx, hy | hy⟩ <;> refine ⟨by omega, ?_⟩ <;> [left; right; left; right] <;> omega
      simp only [h1, h2]
    have hmap : ∀ (τ : PauliType) (v : ℤ × ℤ →₀ ZMod 2),
        (Finsupp.mapDomain (fun x : ℤ × ℤ => (x.1 + Multiplicative.toAdd g, x.2 - Multiplicative.toAdd g))
          (Finsupp.mapRange (emCliff zpar g) (emCliff zpar g).map_zero (ofType τ v))) q =
          emCliff zpar g (v (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g) • τ.vec) := by
      intro τ v
      have hq : q = ((q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g).1 + Multiplicative.toAdd g,
          (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g).2 - Multiplicative.toAdd g) := by
        ext <;> ring
      conv_lhs => rw [hq]
      rw [Finsupp.mapDomain_apply hinj, Finsupp.mapRange_apply]
      rfl
    rcases Int.even_or_odd (Multiplicative.toAdd g) with hg | hg
    · have hc0 := emCliff_zpar_even g hg
      rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
      · have h1' : Even (c.1 + Multiplicative.toAdd g) := h1.add hg
        have h2' : Even (c.2 - Multiplicative.toAdd g) := h2.sub hg
        simp only [h1, h2, h1', h2', and_self, ↓reduceIte, Xop]
        rw [hmap .X (nbrs c), hc0]
        simp [ofType, hnbr]
      · have h1' : Even (c.1 + Multiplicative.toAdd g) := h1.add hg
        have h2' : Odd (c.2 - Multiplicative.toAdd g) := h2.sub_even hg
        simp [h1, Int.not_even_iff_odd.mpr h2, Int.not_odd_iff_even.mpr h1,
          h1', Int.not_even_iff_odd.mpr h2', Int.not_odd_iff_even.mpr h1']
      · have h1' : Odd (c.1 + Multiplicative.toAdd g) := h1.add_even hg
        have h2' : Even (c.2 - Multiplicative.toAdd g) := h2.sub hg
        simp [Int.not_even_iff_odd.mpr h1, h2, Int.not_odd_iff_even.mpr h2,
          Int.not_even_iff_odd.mpr h1', h2', Int.not_odd_iff_even.mpr h2']
      · have h1' : Odd (c.1 + Multiplicative.toAdd g) := h1.add_even hg
        have h2' : Odd (c.2 - Multiplicative.toAdd g) := h2.sub_even hg
        simp only [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr h2,
          Int.not_even_iff_odd.mpr h1', Int.not_even_iff_odd.mpr h2',
          h1, h2, h1', h2', and_self, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide, Zop]
        rw [hmap .Z (nbrs c), hc0]
        simp [ofType, hnbr]
    · have hc1 := emCliff_zpar_odd g hg
      rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
      · have h1' : Odd (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Odd (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp only [h1, h2, h1', h2', Int.not_even_iff_odd.mpr h1', Int.not_even_iff_odd.mpr h2',
          and_self, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide]
        rw [Xop, hmap .X (nbrs c), hc1]
        simp only [Zop, ofType, Finsupp.mapRange_apply, hnbr]
        have hhad : hadamard (nbrs c (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g) • PauliType.X.vec) =
            nbrs c (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g) • PauliType.Z.vec := by
          rw [map_smul]; rfl
        rw [hhad]
      · have h1' : Odd (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Even (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp [h1, Int.not_even_iff_odd.mpr h2, Int.not_odd_iff_even.mpr h1,
          h2', Int.not_even_iff_odd.mpr h1', Int.not_odd_iff_even.mpr h2']
      · have h1' : Even (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Odd (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp [Int.not_even_iff_odd.mpr h1, h2, Int.not_odd_iff_even.mpr h2,
          h1', Int.not_even_iff_odd.mpr h2', Int.not_odd_iff_even.mpr h1']
      · have h1' : Even (c.1 + Multiplicative.toAdd g) := h1.add_odd hg
        have h2' : Even (c.2 - Multiplicative.toAdd g) := h2.sub_odd hg
        simp only [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr h2,
          h1, h2, h1', h2', and_self, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide]
        rw [Zop, hmap .Z (nbrs c), hc1]
        simp only [Xop, ofType, Finsupp.mapRange_apply, hnbr]
        have hhad : hadamard (nbrs c (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g) • PauliType.Z.vec) =
            nbrs c (q.1 - Multiplicative.toAdd g, q.2 + Multiplicative.toAdd g) • PauliType.X.vec := by
          rw [map_smul]; rfl
        rw [hhad]

private lemma tc_isRightSection : IsRightSection tcAct tcRep tcElt := by
  constructor
  · intro x
    simp [tcAct, tcRep, tcElt]
  · intro x g
    simp [tcAct, tcRep]

private lemma support_ofType_nbrs (τ : PauliType) (p : ℤ × ℤ) :
    (ofType τ (nbrs p)).support = {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} := by
  ext q
  simp only [Finsupp.mem_support_iff, ofType, Finsupp.mapRange_apply, Finset.mem_insert,
    Finset.mem_singleton, nbrs_apply]
  have hv : τ.vec ≠ 0 := by cases τ <;> decide
  have hsmul : ∀ k : ZMod 2, k • τ.vec ≠ 0 ↔ k ≠ 0 := by
    intro k
    have hcases : k = 0 ∨ k = 1 := by
      have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact this k
    rcases hcases with rfl | rfl <;> simp [hv]
  rw [hsmul]
  constructor
  · intro h
    by_cases hA : q = (p.1 + 1, p.2)
    · left; exact hA
    · by_cases hB : q = (p.1 - 1, p.2)
      · right; left; exact hB
      · by_cases hC : q = (p.1, p.2 + 1)
        · right; right; left; exact hC
        · by_cases hD : q = (p.1, p.2 - 1)
          · right; right; right; exact hD
          · exfalso; apply h
            rw [if_neg (by rintro ⟨hy, hx | hx⟩ <;> [apply hA; apply hB] <;> ext <;> omega),
                if_neg (by rintro ⟨hx, hy | hy⟩ <;> [apply hC; apply hD] <;> ext <;> omega)]
            decide
  · rintro (rfl | rfl | rfl | rfl)
    · rw [if_pos ⟨rfl, Or.inl rfl⟩, if_neg (by rintro ⟨hx, _⟩; omega)]; decide
    · rw [if_pos ⟨rfl, Or.inr rfl⟩, if_neg (by rintro ⟨hx, _⟩; omega)]; decide
    · rw [if_neg (by rintro ⟨hy, _⟩; omega), if_pos ⟨rfl, Or.inl rfl⟩]; decide
    · rw [if_neg (by rintro ⟨hy, _⟩; omega), if_pos ⟨rfl, Or.inr rfl⟩]; decide

private lemma quotOp_ofType_nbrs (c : ℤ × ℤ) (hc : (Even c.1 ∧ Even c.2) ∨ (Odd c.1 ∧ Odd c.2)) :
    quotOp (emCliff zpar) tcRep tcElt (toricCode.stab c) =
      pauliAt .Y (c.1 + c.2 - 1, 0) + pauliAt .Y (c.1 + c.2 + 1, 0) := by
  have hsum4 : ∀ (τ : PauliType),
      quotOp (emCliff zpar) tcRep tcElt (ofType τ (nbrs c)) =
        single (c.1 + c.2 + 1, 0) ((emCliff zpar (tcElt (c.1 + 1, c.2))).symm τ.vec) +
        single (c.1 + c.2 - 1, 0) ((emCliff zpar (tcElt (c.1 - 1, c.2))).symm τ.vec) +
        single (c.1 + c.2 + 1, 0) ((emCliff zpar (tcElt (c.1, c.2 + 1))).symm τ.vec) +
        single (c.1 + c.2 - 1, 0) ((emCliff zpar (tcElt (c.1, c.2 - 1))).symm τ.vec) := by
    intro τ
    rw [quotOp, support_ofType_nbrs]
    have h12 : (c.1 + 1, c.2) ∉ ({(c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.ext_iff]; omega
    have h23 : (c.1 - 1, c.2) ∉ ({(c.1, c.2 + 1), (c.1, c.2 - 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.ext_iff]
    have h34 : (c.1, c.2 + 1) ∉ ({(c.1, c.2 - 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.ext_iff]; omega
    rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_insert h34, Finset.sum_singleton]
    have hval : ∀ q, q ∈ (nbrs c).support → ofType τ (nbrs c) q = τ.vec := by
      intro q hq
      simp only [Finsupp.mem_support_iff, nbrs_apply] at hq
      have h1 : nbrs c q = 1 := by
        simp only [nbrs_apply]
        by_cases hH : q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1)
        · rw [if_pos hH, if_neg (by rintro ⟨hx, _⟩; omega)]; decide
        · by_cases hV : q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1)
          · rw [if_neg hH, if_pos hV]; decide
          · exfalso; apply hq; simp [hH, hV]
      simp [ofType, h1]
    have hv1 : ofType τ (nbrs c) (c.1 + 1, c.2) = τ.vec := by
      apply hval; simp [Finsupp.mem_support_iff, nbrs_apply]
    have hv2 : ofType τ (nbrs c) (c.1 - 1, c.2) = τ.vec := by
      apply hval; simp [Finsupp.mem_support_iff, nbrs_apply]
    have hv3 : ofType τ (nbrs c) (c.1, c.2 + 1) = τ.vec := by
      apply hval; simp [Finsupp.mem_support_iff, nbrs_apply]
    have hv4 : ofType τ (nbrs c) (c.1, c.2 - 1) = τ.vec := by
      apply hval; simp [Finsupp.mem_support_iff, nbrs_apply]
    rw [hv1, hv2, hv3, hv4]
    simp only [tcRep]
    have e1 : c.1 + 1 + c.2 = c.1 + c.2 + 1 := by ring
    have e2 : c.1 - 1 + c.2 = c.1 + c.2 - 1 := by ring
    have e3 : c.1 + (c.2 + 1) = c.1 + c.2 + 1 := by ring
    have e4 : c.1 + (c.2 - 1) = c.1 + c.2 - 1 := by ring
    rw [e1, e2, e3, e4]
    abel
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hstab : toricCode.stab c = Xop (nbrs c) := by
      simp [CellCx.stab, toricCode, h1, h2]
    rw [hstab, Xop, hsum4 .X]
    have hev : Even (-c.2) := h2.neg
    have hodd1 : Odd (-(c.2 + 1)) := (h2.add_one).neg
    have hodd2 : Odd (-(c.2 - 1)) := (my_even_sub_one h2).neg
    simp only [tcElt]
    rw [emCliff_zpar_even _ (by simpa using hev),
      emCliff_zpar_odd _ (by simpa using hodd1),
      emCliff_zpar_odd _ (by simpa using hodd2)]
    refine Finsupp.ext fun q => ?_
    simp only [pauliAt, single, Finsupp.add_apply, Finsupp.single_apply,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    have hzx : hadamard.symm PauliType.X.vec = PauliType.Z.vec := rfl
    simp only [hzx]
    by_cases hA : (c.1 + c.2 + 1, (0 : ℤ)) = q
    · have hB : (c.1 + c.2 - 1, (0 : ℤ)) ≠ q := by
        intro hB; simp only [Prod.ext_iff] at hA hB; omega
      simp only [hA, hB, ↓reduceIte, add_zero, zero_add]
      decide
    · by_cases hB : (c.1 + c.2 - 1, (0 : ℤ)) = q
      · simp only [hA, hB, ↓reduceIte, add_zero, zero_add]
        decide
      · simp only [hA, hB, ↓reduceIte, add_zero]
  · have hstab : toricCode.stab c = Zop (nbrs c) := by
      simp [CellCx.stab, toricCode, Int.not_even_iff_odd.mpr h1, h1, h2]
    rw [hstab, Zop, hsum4 .Z]
    have hodd : Odd (-c.2) := h2.neg
    have hev1 : Even (-(c.2 + 1)) := (h2.add_one).neg
    have hev2 : Even (-(c.2 - 1)) := (my_odd_sub_one h2).neg
    simp only [tcElt]
    rw [emCliff_zpar_odd _ (by simpa using hodd),
      emCliff_zpar_even _ (by simpa using hev1),
      emCliff_zpar_even _ (by simpa using hev2)]
    refine Finsupp.ext fun q => ?_
    simp only [pauliAt, single, Finsupp.add_apply, Finsupp.single_apply,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    have hxz : hadamard.symm PauliType.Z.vec = PauliType.X.vec := rfl
    simp only [hxz]
    by_cases hA : (c.1 + c.2 + 1, (0 : ℤ)) = q
    · have hB : (c.1 + c.2 - 1, (0 : ℤ)) ≠ q := by
        intro hB; simp only [Prod.ext_iff] at hA hB; omega
      simp only [hA, hB, ↓reduceIte, add_zero, zero_add]
      decide
    · by_cases hB : (c.1 + c.2 - 1, (0 : ℤ)) = q
      · simp only [hA, hB, ↓reduceIte, add_zero, zero_add]
        decide
      · simp only [hA, hB, ↓reduceIte, add_zero]

theorem solution :
    toricCode.IsValid ∧ IsEmSymR toricCode tcAct zpar ∧ IsRightSection tcAct tcRep tcElt ∧
    Submodule.span (ZMod 2)
        {P | ∃ c, (toricCode.deg c = -1 ∨ toricCode.deg c = 1) ∧
          P = quotOp (emCliff zpar) tcRep tcElt (toricCode.stab c)} =
      Submodule.span (ZMod 2) (Set.range yyStab) := by
  refine ⟨tc_isValid, tc_isEmSymR, tc_isRightSection, ?_⟩
  congr 1
  ext P
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hpar : (Even c.1 ∧ Even c.2) ∨ (Odd c.1 ∧ Odd c.2) := by
      simp only [toricCode] at hc
      split_ifs at hc with h1 h2
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hc
    rw [quotOp_ofType_nbrs c hpar]
    have heven : Even (c.1 + c.2) := by
      rcases hpar with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      · exact ⟨a + b, by omega⟩
      · exact ⟨a + b + 1, by omega⟩
    rcases heven with ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    simp only [yyStab]
    have e1 : 2 * (k - 1) + 1 = c.1 + c.2 - 1 := by omega
    have e2 : 2 * (k - 1) + 3 = c.1 + c.2 + 1 := by omega
    rw [e1, e2]
  · rintro ⟨i, rfl⟩
    refine ⟨(2 * i + 2, 0), ?_, ?_⟩
    · left
      have h1 : Even (2 * i + 2) := ⟨i + 1, by ring⟩
      have h2 : Even (0 : ℤ) := ⟨0, rfl⟩
      simp [toricCode, h1, h2]
    · have h1 : Even (2 * i + 2) := ⟨i + 1, by ring⟩
      have h2 : Even (0 : ℤ) := ⟨0, rfl⟩
      rw [quotOp_ofType_nbrs (2 * i + 2, 0) (Or.inl ⟨h1, h2⟩)]
      simp only [yyStab]
      have e1 : 2 * i + 2 + 0 - 1 = 2 * i + 1 := by ring
      have e2 : 2 * i + 2 + 0 + 1 = 2 * i + 3 := by ring
      rw [e1, e2]
