-- Prove2me | solution 1 for AutobidInapprox.not_gadget_high_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:29:10.085981+00:00
-- url     : https://prove2.me/submissions/2aac9c0a-436f-484c-9211-f24f50febf53

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem ngs_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem ngs_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem ngs_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem solution (ε M : ℝ) (hε : 0 < ε)
    (hM : 1 + 2 * ε < (1 - ε / (2 + 2 * ε)) ^ 4 * M) :
    ∃ (I : Instance (Fin 4) (Fin 3)) (m : Fin 4 → ℝ) (x : Fin 4 → Fin 3 → ℝ),
      I.M = M ∧ I.val 0 0 = 1 + ε ∧ I.val 0 1 = 1 ∧ I.val 0 2 = 1 / I.M ∧
      I.IsApproxEquilibrium (ε / (2 + 2 * ε)) m x ∧
      I.highestOther m 0 0 = 1 ∧ 1 + 2 * ε ≤ I.highestOther m 0 1 ∧
      (1 - ε / (2 + 2 * ε)) ^ 2 * I.highestOther m 0 1 ≤ 1 + 2 * ε ∧
      1 ≤ I.highestOther m 0 2 ∧ 1 + 2 * ε < (1 - ε / (2 + 2 * ε)) ^ 3 * m 0 := by
  set β := ε / (2 + 2 * ε) with hβdef
  have h22 : 0 < 2 + 2 * ε := by linarith
  have hβ0 : 0 ≤ β := div_nonneg hε.le h22.le
  have hβ1 : β < 1 / 2 := by
    rw [hβdef, div_lt_iff₀ h22]; linarith
  have hkey : (1 - β) * (2 + 2 * ε) = 2 + ε := by
    rw [hβdef]; field_simp; ring
  have h1β : 0 < 1 - β := by linarith
  have hq4 : (1 - β) ^ 4 ≤ (1 - β) ^ 3 := pow_le_pow_of_le_one h1β.le (by linarith) (by norm_num)
  have hq3 : (1 - β) ^ 3 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
  have hMpos : 0 < M := by
    by_contra hc; push Not at hc
    have : (1 - β) ^ 4 * M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  have hM3 : 1 + 2 * ε < (1 - β) ^ 3 * M := by
    have := mul_le_mul_of_nonneg_right hq4 hMpos.le; linarith
  have hM1 : 1 + 2 * ε < M := by
    have := mul_le_mul_of_nonneg_right hq3 hMpos.le; linarith
  let V : Fin 4 → Fin 3 → ℝ :=
    ![![1 + ε, 1, 1 / M], ![1 / M, 0, 0], ![0, 1 + 2 * ε, 0], ![0, 0, 1]]
  let I : Instance (Fin 4) (Fin 3) := ⟨V, M, fun _ => 0, fun _ _ => 0⟩
  let m : Fin 4 → ℝ := ![M, M, 1, 1]
  let x : Fin 4 → Fin 3 → ℝ := ![![1, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  have hbid : ∀ i j, I.bid m i j = m i * V i j := fun _ _ => rfl
  have hMne : M ≠ 0 := hMpos.ne'
  -- the prices
  have p00 : I.highestOther m 0 0 = 1 := by
    apply le_antisymm
    · apply ngs_ho_le I m 0 0 zero_le_one
      intro i' hi'
      fin_cases i'
      · exact absurd rfl hi'
      all_goals simp [hbid, m, V, hMne]
    · have := ngs_bid_le_ho I m (i := 0) (i' := 1) (by decide) 0
      simpa [hbid, m, V, hMne] using this
  have p01 : I.highestOther m 0 1 = 1 + 2 * ε := by
    apply le_antisymm
    · apply ngs_ho_le I m 0 1 (by linarith)
      intro i' hi'
      fin_cases i'
      · exact absurd rfl hi'
      all_goals simp [hbid, m, V]; try linarith
    · have := ngs_bid_le_ho I m (i := 0) (i' := 2) (by decide) 1
      simpa [hbid, m, V] using this
  have p02 : 1 ≤ I.highestOther m 0 2 := by
    have := ngs_bid_le_ho I m (i := 0) (i' := 3) (by decide) 2
    simpa [hbid, m, V] using this
  have p32 : I.highestOther m 3 2 = 1 := by
    apply le_antisymm
    · apply ngs_ho_le I m 3 2 zero_le_one
      intro i' hi'
      fin_cases i'
      · simp [hbid, m, V, hMne]
      · simp [hbid, m, V]
      · simp [hbid, m, V]
      · exact absurd rfl hi'
    · have := ngs_bid_le_ho I m (i := 3) (i' := 0) (by decide) 2
      simpa [hbid, m, V, hMne] using this
  have r0 : (1 - β) * ∑ j, x 0 j * I.highestOther m 0 j ≤ ∑ j, x 0 j * I.val 0 j := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, p00, p01]
    simp [x, V, I]
    nlinarith
  have r12 : ∀ i : Fin 4, (i = 1 ∨ i = 2) →
      (1 - β) * ∑ j, x i j * I.highestOther m i j ≤ ∑ j, x i j * I.val i j := by
    intro i hi
    rcases hi with rfl | rfl <;> simp [Fin.sum_univ_three, x]
  have r3 : (1 - β) * ∑ j, x 3 j * I.highestOther m 3 j ≤ ∑ j, x 3 j * I.val 3 j := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, p32]
    simp [x, V, I]
    linarith
  have q2 : ∑ j, x 2 j * I.val 2 j ≤ (1 + β) * ∑ j, x 2 j * I.highestOther m 2 j := by
    simp [Fin.sum_univ_three, x]
  have q3 : ∑ j, x 3 j * I.val 3 j ≤ (1 + β) * ∑ j, x 3 j * I.highestOther m 3 j := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, p32]
    simp [x, V, I]
    linarith
  refine ⟨I, m, x, rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, p00, p01.ge, ?_, p02, ?_⟩
  · intro i; fin_cases i <;> simp [m, I] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx i'
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;> fin_cases i' <;>
      simp [hbid, m, V, hMne] <;> nlinarith
  · intro j; fin_cases j <;> simp [x, Fin.sum_univ_four]
  · intro i
    fin_cases i
    · exact r0
    · exact r12 1 (Or.inl rfl)
    · exact r12 2 (Or.inr rfl)
    · exact r3
  · intro i hi
    fin_cases i
    · exact absurd (show m 0 = I.M from rfl) hi
    · exact absurd (show m 1 = I.M from rfl) hi
    · exact q2
    · exact q3
  · rw [p01]
    have : (1 - β) ^ 2 ≤ 1 := pow_le_one₀ h1β.le (by linarith)
    nlinarith
  · simpa [m] using hM3
