-- Prove2me | solution 1 for SelectiveDisclosure.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:33:13.087878+00:00
-- url     : https://prove2.me/submissions/28a5cce0-b303-4d8d-bc55-5b114398ca9d

import Mathlib
import Definitions.hex_7a.hex_4f.Def_SelectiveDisclosure_ustar

namespace SelectiveDisclosure

namespace G1Aux

variable {k : ℕ} {πv u : ℕ → ℝ} {uS : ℝ}

theorem S_lt_one (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i < k) :
    ∑ j ∈ Finset.Icc 1 i, πv j < 1 := by
  have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc le_rfl hi.le
  have hk : k ∈ Finset.Icc 1 k \ Finset.Icc 1 i := by
    simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have h1 := Finset.sum_sdiff hsub (f := πv)
  have h2 : 0 < ∑ j ∈ Finset.Icc 1 k \ Finset.Icc 1 i, πv j :=
    Finset.sum_pos (fun j hj => hG.pos j (Finset.mem_sdiff.1 hj).1) ⟨k, hk⟩
  linarith [hG.sum_one]

theorem sum_succ (f : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ Finset.Icc 1 (i + 1), f j = ∑ j ∈ Finset.Icc 1 i, f j + f (i + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

/-- the real value of `u*_i` for `i < k` -/
noncomputable def v (πv u : ℕ → ℝ) (uS : ℝ) (i : ℕ) : ℝ :=
  (uS - ∑ j ∈ Finset.Icc 1 i, πv j * u j) / (1 - ∑ j ∈ Finset.Icc 1 i, πv j)

theorem ustar_eq {i : ℕ} (hi : i < k) : ustar k πv u uS i = (v πv u uS i : EReal) := by
  simp [ustar, v, hi]

theorem ustar_top {i : ℕ} (hi : k ≤ i) : ustar k πv u uS i = ⊤ := by
  simp [ustar, not_lt.2 hi]

theorem v_mul (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i < k) :
    v πv u uS i * (1 - ∑ j ∈ Finset.Icc 1 i, πv j) = uS - ∑ j ∈ Finset.Icc 1 i, πv j * u j := by
  unfold v; rw [div_mul_cancel₀]; linarith [S_lt_one hG hi]

/-- equation (4) -/
theorem eq4 (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i + 1 < k) :
    (1 - ∑ j ∈ Finset.Icc 1 (i + 1), πv j) * (v πv u uS i - v πv u uS (i + 1)) =
      πv (i + 1) * (u (i + 1) - v πv u uS i) := by
  have h1 := v_mul hG (i := i) (by omega)
  have h2 := v_mul hG hi
  rw [sum_succ, sum_succ] at *
  linear_combination h1 - h2

/-- equation (5) -/
theorem eq5 (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i + 1 < k) :
    (1 - ∑ j ∈ Finset.Icc 1 i, πv j) * (v πv u uS i - v πv u uS (i + 1)) =
      πv (i + 1) * (u (i + 1) - v πv u uS (i + 1)) := by
  have h1 := v_mul hG (i := i) (by omega)
  have h2 := v_mul hG hi
  rw [sum_succ, sum_succ] at *
  linear_combination h1 - h2

theorem last_ge (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i + 1 = k) :
    u (i + 1) < v πv u uS i := by
  have h1 := v_mul hG (i := i) (by omega)
  have hS : ∑ j ∈ Finset.Icc 1 k, πv j = ∑ j ∈ Finset.Icc 1 i, πv j + πv (i + 1) := by
    rw [← hi, sum_succ]
  have hT : ∑ j ∈ Finset.Icc 1 k, πv j * u j =
      ∑ j ∈ Finset.Icc 1 i, πv j * u j + πv (i + 1) * u (i + 1) := by
    rw [← hi, sum_succ]
  have hpos : 0 < πv (i + 1) := hG.pos _ (by simp only [Finset.mem_Icc]; omega)
  have hsum := hG.sum_one
  have hsub := hG.disclosure_suboptimal
  have ha : 1 - ∑ j ∈ Finset.Icc 1 i, πv j = πv (i + 1) := by linarith
  rw [ha] at h1
  by_contra hc
  push Not at hc
  nlinarith

theorem sign_iff {a p X Y : ℝ} (ha : 0 < a) (hp : 0 < p) (h : a * X = p * Y) :
    0 ≤ X ↔ 0 ≤ Y := by
  rw [← mul_nonneg_iff_of_pos_left ha, h, mul_nonneg_iff_of_pos_left hp]

/-- `u_{i+1} ≤ u*_i ↔ u*_i ≤ u*_{i+1}` for `i + 1 < k`. -/
theorem B_iff (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i + 1 < k) :
    u (i + 1) ≤ v πv u uS i ↔ v πv u uS i ≤ v πv u uS (i + 1) := by
  have h := eq4 hG hi
  have ha : 0 < 1 - ∑ j ∈ Finset.Icc 1 (i + 1), πv j := by linarith [S_lt_one hG hi]
  have hp : 0 < πv (i + 1) := hG.pos _ (by simp only [Finset.mem_Icc]; omega)
  have h' : (1 - ∑ j ∈ Finset.Icc 1 (i + 1), πv j) * (v πv u uS (i + 1) - v πv u uS i) =
      πv (i + 1) * (v πv u uS i - u (i + 1)) := by linear_combination -h
  have := sign_iff ha hp h'
  constructor
  · intro h1; linarith [this.2 (by linarith)]
  · intro h1; linarith [this.1 (by linarith)]

/-- `u*_{i+1} ≤ u_{i+1} ↔ u*_{i+1} ≤ u*_i` for `i + 1 < k`. -/
theorem A_iff (hG : IsG1Setup k πv u uS) {i : ℕ} (hi : i + 1 < k) :
    v πv u uS (i + 1) ≤ u (i + 1) ↔ v πv u uS (i + 1) ≤ v πv u uS i := by
  have h := eq5 hG hi
  have ha : 0 < 1 - ∑ j ∈ Finset.Icc 1 i, πv j := by linarith [S_lt_one hG (i := i) (by omega)]
  have hp : 0 < πv (i + 1) := hG.pos _ (by simp only [Finset.mem_Icc]; omega)
  have := sign_iff ha hp h
  constructor
  · intro h1; linarith [this.2 (by linarith)]
  · intro h1; linarith [this.1 (by linarith)]

end G1Aux

end SelectiveDisclosure

open SelectiveDisclosure SelectiveDisclosure.G1Aux in
theorem solution (k : ℕ) (πv u : ℕ → ℝ) (uS : ℝ) (hG : IsG1Setup k πv u uS) (i : ℕ)
    (hi1 : 1 ≤ i) (hik : i + 1 ≤ k) :
    ((u i : EReal) ≥ ustar k πv u uS i ∧ ustar k πv u uS i ≥ (u (i + 1) : EReal)) ↔
      min (ustar k πv u uS (i + 1)) (ustar k πv u uS (i - 1)) ≥ ustar k πv u uS i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [ustar_eq (show m + 1 < k by omega), ustar_eq (show m < k by omega)]
  have hA := A_iff hG (i := m) (by omega)
  rcases Nat.lt_or_ge (m + 1 + 1) k with h | h
  · rw [ustar_eq h]
    have hB := B_iff hG h
    simp only [ge_iff_le, EReal.coe_le_coe_iff, le_min_iff]
    rw [hA, hB]; tauto
  · rw [ustar_top h]
    have hl := last_ge hG (i := m + 1) (by omega)
    simp only [ge_iff_le, EReal.coe_le_coe_iff, le_min_iff, le_top, true_and]
    rw [hA]; constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, hl.le⟩
