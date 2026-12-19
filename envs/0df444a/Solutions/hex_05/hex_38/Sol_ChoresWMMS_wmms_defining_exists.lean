-- Prove2me | solution 1 for ChoresWMMS.wmms_defining_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:31:42.550811+00:00
-- url     : https://prove2.me/submissions/a675827f-4e7f-4d04-b9b7-805cd2bf7adf

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

open ChoresWMMS Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) :
    (∀ A : M → N, WMMS I i ≤ I.w i * unfairness I i A) ∧
    (∀ A : M → N, IsWMMSDefining I i A ↔ unfairness I i A = WMMS I i / I.w i) ∧
    (∃ A : M → N, IsWMMSDefining I i A) := by
  have hwi : I.w i ≠ 0 := ne_of_gt (hI.1 i)
  set μ := (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I i A) with hμ
  have hW : WMMS I i / I.w i = μ := by
    unfold WMMS; rw [← hμ]; field_simp
  have hle : ∀ A, μ ≤ unfairness I i A := fun A => inf'_le _ (mem_univ A)
  have hiff : ∀ A : M → N, IsWMMSDefining I i A ↔ unfairness I i A = WMMS I i / I.w i := by
    intro A
    rw [hW]
    unfold IsWMMSDefining
    rw [hW]
    constructor
    · intro h
      apply le_antisymm _ (hle A)
      unfold unfairness
      exact sup'_le _ _ fun j _ => h j
    · intro h j
      rw [← h]
      unfold unfairness
      exact le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j)
  refine ⟨?_, hiff, ?_⟩
  · intro A
    unfold WMMS
    rw [← hμ]
    exact mul_le_mul_of_nonneg_left (hle A) (hI.1 i).le
  · obtain ⟨A, -, hA⟩ := exists_mem_eq_inf' (s := (univ : Finset (M → N))) univ_nonempty
      (fun A => unfairness I i A)
    refine ⟨A, (hiff A).2 ?_⟩
    rw [hW, ← hA]
