-- Prove2me | solution 1 for ChoresWMMS.approximate_share_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:15:31.141014+00:00
-- url     : https://prove2.me/submissions/dcc56fa6-c840-4c62-9308-c4c47fb4fce5

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) (δ : ℝ) (B : M → N)
    (hB : I.w i * unfairness I i B ≤ (1 + δ) * WMMS I i) :
    WMMS I i ≤ I.w i * unfairness I i B ∧
      I.w i * unfairness I i B ≤ (1 + δ) * WMMS I i ∧
      (0 < I.w i * unfairness I i B →
        ∀ j, ∑ e ∈ bundle B j, I.w i * I.v i e / (I.w i * unfairness I i B) ≤ I.w j) := by
  have hwi : 0 < I.w i := hI.1 i
  refine ⟨?_, hB, ?_⟩
  · unfold WMMS
    exact mul_le_mul_of_nonneg_left
      (inf'_le (fun A => unfairness I i A) (mem_univ B)) hwi.le
  · intro hpos j
    have hu : 0 < unfairness I i B := by
      rcases lt_or_ge 0 (unfairness I i B) with h | h
      · exact h
      · nlinarith
    have hwj : 0 < I.w j := hI.1 j
    have hle : I.cost i (bundle B j) / I.w j ≤ unfairness I i B :=
      le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ j)
    have hs : ∑ e ∈ bundle B j, I.w i * I.v i e / (I.w i * unfairness I i B)
        = I.cost i (bundle B j) / unfairness I i B := by
      unfold Instance.cost
      rw [sum_div]
      refine sum_congr rfl (fun e _ => ?_)
      field_simp
    rw [hs, div_le_iff₀ hu]
    rw [div_le_iff₀ hwj] at hle
    linarith
