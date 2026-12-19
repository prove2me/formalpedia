-- Prove2me | solution 1 for ChoresWMMS.wmms_proportional_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:57:01.316225+00:00
-- url     : https://prove2.me/submissions/8c062bd6-d9c6-4e3b-b632-6ceb729c19ed

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hpos : ∀ j, 0 < I.w j) (i : N) :
    WMMS I i = I.w i * I.cost i univ / ∑ j, I.w j ↔
      ∃ A : M → N, ∀ j, I.cost i (bundle A j) = I.w j * I.cost i univ / ∑ l, I.w l := by
  have hS : 0 < ∑ j, I.w j := Finset.sum_pos (fun j _ => hpos j) univ_nonempty
  set P := I.cost i univ / ∑ l, I.w l with hP
  have htot : ∀ A : M → N, I.cost i univ = ∑ j, I.cost i (bundle A j) := by
    intro A; unfold Instance.cost bundle; rw [← Finset.sum_fiberwise univ A]
  have hle : ∀ (A : M → N) j, I.cost i (bundle A j) ≤ unfairness I i A * I.w j := by
    intro A j
    have h := Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
    rw [div_le_iff₀ (hpos j)] at h; exact h
  -- lower bound: P ≤ U(A) for all A
  have hlow : ∀ A : M → N, P ≤ unfairness I i A := by
    intro A
    rw [hP, div_le_iff₀ hS, htot A, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hle A j)
  have hW : WMMS I i = I.w i * univ.inf' univ_nonempty (fun A => unfairness I i A) := rfl
  have hform : ∀ j, I.w j * I.cost i univ / ∑ l, I.w l = I.w j * P := by
    intro j; rw [hP, mul_div_assoc]
  simp_rw [hform]
  constructor
  · intro h
    obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
      (fun A => unfairness I i A)
    have hUB : unfairness I i B = P := by
      rw [hW, hB] at h
      have := hpos i
      have h2 : I.w i * unfairness I i B = I.w i * P := h
      exact mul_left_cancel₀ this.ne' h2
    refine ⟨B, ?_⟩
    have hsum : ∑ j, (P * I.w j - I.cost i (bundle B j)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← htot B, hP]
      field_simp; ring
    have hnn : ∀ j ∈ (univ : Finset N), 0 ≤ P * I.w j - I.cost i (bundle B j) := by
      intro j _; have := hle B j; rw [hUB] at this; linarith
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (mem_univ j)
    linarith
  · rintro ⟨A, hA⟩
    rw [hW]
    congr 1
    apply le_antisymm
    · refine le_trans (Finset.inf'_le _ (mem_univ A)) ?_
      unfold unfairness
      apply Finset.sup'_le; intro j _
      rw [hA j, mul_div_cancel_left₀ _ (hpos j).ne']
    · apply Finset.le_inf'; intro B _; exact hlow B
