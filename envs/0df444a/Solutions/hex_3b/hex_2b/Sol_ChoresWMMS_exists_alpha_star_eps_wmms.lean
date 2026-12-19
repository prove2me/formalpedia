-- Prove2me | solution 1 for ChoresWMMS.exists_alpha_star_eps_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:21:39.30317+00:00
-- url     : https://prove2.me/submissions/2d9e970f-c26a-42fc-9365-1eab650da9bb

import Theorems.hex_c3.hex_d3.Thm_ChoresWMMS_exists_alpha_wmms

open Finset ChoresWMMS

theorem solution (ε : ℝ) (hε : 0 < ε) {N M : Type} [Fintype N] [DecidableEq N]
    [Nonempty N] [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I
      (sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) + ε) A := by
  set S := (fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}
  have hne : S.Nonempty := ⟨_, ⟨((2:ℝ), (3:ℝ)), ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  obtain ⟨a, ⟨p0, ⟨hp1, hp2⟩, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + ε by linarith)
  obtain ⟨A, hA⟩ := exists_alpha_wmms p0.1 p0.2 hp1 hp2 I hI
  refine ⟨A, fun i => ?_⟩
  have hW : 0 ≤ WMMS I i := by
    unfold WMMS
    apply mul_nonneg (hI.1 i).le
    apply le_inf'
    intro B _
    apply le_trans _ (le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ i))
    exact div_nonneg (sum_nonneg (fun e _ => hI.2 i e)) (hI.1 i).le
  exact le_trans (hA i) (mul_le_mul_of_nonneg_right ha.le hW)
