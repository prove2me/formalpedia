-- Prove2me | solution 1 for AutobidInapprox.irrational_equilibrium_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:54:08.945476+00:00
-- url     : https://prove2.me/submissions/949e1554-949c-4a13-8ea2-737bf3d14375

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

open AutobidInapprox

theorem solution (m : Fin 2 → ℝ) (x : Fin 2 → Fin 3 → ℝ)
    (heq : (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsEquilibrium m x) :
    (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).welfare x = (5 + √5) / 2 ∧
    (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).revenue m x = (5 + √5) / 2 ∧ Irrational ((5 + √5) / 2) := by
  set I : Instance (Fin 2) (Fin 3) := ⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ with hI
  obtain ⟨hm, hx, htop, hall, hros, hpace⟩ := heq
  have hM : I.M = 4 := rfl
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, hI]
  have hprice : ∀ i j, I.price m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j; unfold Instance.price; rw [heff, hho]
    exact max_eq_right (le_max_right _ _)
  have ha := hm 0
  have hc := hm 1
  rw [hM] at ha hc
  have hb00 : I.bid m 0 0 = m 0 := by simp [Instance.bid, hI]
  have hb01 : I.bid m 0 1 = m 0 := by simp [Instance.bid, hI]
  have hb02 : I.bid m 0 2 = 0 := by simp [Instance.bid, hI]
  have hb10 : I.bid m 1 0 = 0 := by simp [Instance.bid, hI]
  have hb11 : I.bid m 1 1 = 2 * m 1 := by simp [Instance.bid, hI]; ring
  have hb12 : I.bid m 1 2 = m 1 := by simp [Instance.bid, hI]
  have p00 : I.price m 0 0 = 0 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb10]; simp
  have p01 : I.price m 0 1 = 2 * m 1 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb11]; exact max_eq_left (by linarith)
  have p02 : I.price m 0 2 = m 1 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb12]; exact max_eq_left (by linarith)
  have p10 : I.price m 1 0 = m 0 := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb00]; exact max_eq_left (by linarith)
  have p11 : I.price m 1 1 = m 0 := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb01]; exact max_eq_left (by linarith)
  have p12 : I.price m 1 2 = 0 := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb02]; simp
  have hv : I.val = ![![1, 1, 0], ![0, 2, 1]] := rfl
  -- full allocation (no reserve, so nothing stays unsold)
  have hfull : ∀ j, x 0 j + x 1 j = 1 := by
    intro j
    obtain ⟨hle, hlt⟩ := hall j
    rw [Fin.sum_univ_two] at hle hlt
    by_contra hne
    have h := (hlt (lt_of_le_of_ne hle hne))
    have : I.IsTopBid m 0 j ∨ I.IsTopBid m 1 j := by
      by_cases h0 : I.bid m 1 j ≤ I.bid m 0 j
      · left; intro i'; fin_cases i'
        · exact le_rfl
        · exact h0
      · right; intro i'; fin_cases i'
        · show I.bid m 0 j ≤ I.bid m 1 j; exact (not_le.mp h0).le
        · exact le_rfl
    rcases this with ht | ht
    · have := (h 0 ht).1; rw [heff] at this; exact lt_irrefl _ this
    · have := (h 1 ht).1; rw [heff] at this; exact lt_irrefl _ this
  have hx10 : x 1 0 = 0 := by
    by_contra h
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm h)
    have := (htop 1 0 hpos).1 0
    rw [hb00, hb10] at this; linarith
  have hx00 : x 0 0 = 1 := by linarith [hfull 0]
  have hx02 : x 0 2 = 0 := by
    by_contra h
    have hpos : 0 < x 0 2 := lt_of_le_of_ne (hx 0 2).1 (Ne.symm h)
    have := (htop 0 2 hpos).1 1
    rw [hb02, hb12] at this; linarith
  have hx12 : x 1 2 = 1 := by linarith [hfull 2]
  have hx11 : x 1 1 = 1 - x 0 1 := by linarith [hfull 1]
  -- RoS and pacing in closed form
  have hrosA : x 0 1 * (2 * m 1) ≤ 1 + x 0 1 := by
    have h := hros 0
    simp only [Fin.sum_univ_three, hx00, hx02, p00, p01, p02, hv] at h
    simp at h; linarith
  have hrosB : (1 - x 0 1) * m 0 ≤ 2 * (1 - x 0 1) + 1 := by
    have h := hros 1
    simp only [Fin.sum_univ_three, hx10, hx11, hx12, p10, p11, p12, hv] at h
    simp at h; linarith
  have hpaceA : m 0 ≠ 4 → 1 + x 0 1 = x 0 1 * (2 * m 1) := by
    intro hne
    have h := hpace 0 (by rw [hM]; exact hne)
    simp only [Fin.sum_univ_three, hx00, hx02, p00, p01, p02, hv] at h
    simp at h; linarith
  have hpaceB : m 1 ≠ 4 → 2 * (1 - x 0 1) + 1 = (1 - x 0 1) * m 0 := by
    intro hne
    have h := hpace 1 (by rw [hM]; exact hne)
    simp only [Fin.sum_univ_three, hx10, hx11, hx12, p10, p11, p12, hv] at h
    simp at h; linarith
  have hx01 := hx 0 1
  -- both autobidders win part of item 1
  have hApos : 0 < x 0 1 := by
    rcases lt_or_eq_of_le hx01.1 with h | h
    · exact h
    · exfalso
      rw [← h] at hpaceA hrosB
      by_cases h4 : m 0 = 4
      · rw [h4] at hrosB; linarith
      · have := hpaceA h4; linarith
  have hBpos : 0 < 1 - x 0 1 := by
    rcases lt_or_eq_of_le hx01.2 with h | h
    · linarith
    · exfalso
      have htA := (htop 0 1 hApos).1 1
      rw [hb01, hb11] at htA
      rw [h] at hpaceB
      by_cases h4 : m 1 = 4
      · linarith
      · have := hpaceB h4; linarith
  have htA := (htop 0 1 hApos).1 1
  rw [hb01, hb11] at htA
  have htB := (htop 1 1 (by rw [hx11]; exact hBpos)).1 0
  rw [hb01, hb11] at htB
  have hrat : m 0 = 2 * m 1 := le_antisymm htB htA
  have hm0 : m 0 ≠ 4 := by
    intro h4
    have hm1 : m 1 ≠ 4 := by intro h; linarith
    have e := hpaceB hm1
    rw [h4] at e hrosB
    have : x 0 1 = 1 / 2 := by linarith
    rw [this] at hrosA; linarith
  have hm1 : m 1 ≠ 4 := by intro h; apply hm0; linarith
  have eA : x 0 1 * (m 0 - 1) = 1 := by have := hpaceA hm0; rw [hrat] at *; linarith
  have eB : (1 - x 0 1) * (m 0 - 2) = 1 := by have := hpaceB hm1; linarith
  have hquad : (2 * m 0 - 5) ^ 2 = 5 := by linear_combination (4 * (m 0 - 2)) * eA + (4 * (m 0 - 1)) * eB
  have hgt : 2 < m 0 := by
    by_contra h; rw [not_lt] at h
    have : (1 - x 0 1) * (m 0 - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBpos.le (by linarith)
    linarith
  have hnn : 0 ≤ 2 * m 0 - 5 := by
    by_contra h; rw [not_le] at h
    nlinarith
  have hs : √5 = 2 * m 0 - 5 := by
    have := Real.sqrt_sq hnn; rw [hquad] at this; exact this
  have hs5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hm0v : m 0 = (5 + √5) / 2 := by linarith
  have hxa : x 0 1 = (3 - √5) / 2 := by
    have h1 : ((3 - √5) / 2) * (m 0 - 1) = 1 := by rw [hm0v]; nlinarith
    have hne : m 0 - 1 ≠ 0 := by linarith
    have : (x 0 1 - (3 - √5) / 2) * (m 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  have hirr : Irrational ((5 + √5) / 2) := by
    have hirr5 : Irrational √5 := by
      have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
      simpa using this
    have h2 : Irrational ((5 : ℚ) + √5) := hirr5.ratCast_add 5
    have h3 := h2.div_ratCast (q := 2) (by norm_num)
    simpa using h3
  refine ⟨?_, ?_, hirr⟩
  · show I.welfare x = _
    simp only [Instance.welfare, Fin.sum_univ_two, Fin.sum_univ_three, hx00, hx02, hx10, hx11, hx12, hv]
    simp; rw [hxa]; ring
  · show I.revenue m x = _
    simp only [Instance.revenue, Fin.sum_univ_two, Fin.sum_univ_three, hx00, hx02, hx10, hx11, hx12,
      p00, p01, p02, p10, p11, p12]
    linear_combination hm0v - x 0 1 * hrat
