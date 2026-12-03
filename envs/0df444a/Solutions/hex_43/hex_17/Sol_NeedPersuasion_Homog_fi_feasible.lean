-- Prove2me | solution 1 for NeedPersuasion.Homog.fi_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:54.628623+00:00
-- url     : https://prove2.me/submissions/5c0398ad-def3-40dd-9fc4-f92eeeeb9676

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Definitions.hex_0d.hex_c7.Def_NeedPersuasion_Homog_Model

open scoped BigOperators
open NeedPersuasion.Homog

theorem solution (M : Model) (hM : M.Standing) (hH : M.lamH = 0) :
    fi M ∈ PiSM M ∧ 0 < WL M (fi M) := by
  classical
  rcases hM with
    ⟨hlamL, hlamH, hlam_le, huL0, huH0, hnegL, hnegH, hstrictL, hstrictH, hconv⟩
  let N : ℕ := mfi M
  let S : ℝ := ∑' j : ℕ, if j ≤ N then M.lam ^ j else 0
  have huLN : M.uL N < 0 := Nat.sInf_mem hnegL
  have huL_nonneg : ∀ n, n < N → 0 ≤ M.uL n := by
    intro n hn
    by_contra h
    have hneg : M.uL n < 0 := lt_of_not_ge h
    have hle : N ≤ n := Nat.sInf_le hneg
    omega
  have hNpos : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0] at huLN
    linarith
  have hlampos : 0 < M.lam := by simpa [Model.lam, hH] using hlamL
  have hlamnonneg : 0 ≤ M.lam := hlampos.le
  have hweight_support : ∀ j : ℕ, j ∉ Finset.range (N + 1) →
      (if j ≤ N then M.lam ^ j else 0) = 0 := by
    intro j hj
    simp only [Finset.mem_range] at hj
    exact if_neg (by omega)
  have hS_eq : S = ∑ j ∈ Finset.range (N + 1), M.lam ^ j := by
    dsimp [S]
    rw [tsum_eq_sum hweight_support]
    apply Finset.sum_congr rfl
    intro j hj
    exact if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hSpos : 0 < S := by
    rw [hS_eq]
    apply Finset.sum_pos'
    · intro j hj
      exact (pow_pos hlampos j).le
    · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), pow_pos hlampos 0⟩
  have hfi_eq : ∀ n, fi M n = if n ≤ N then M.lam ^ n / S else 0 := by
    intro n
    by_cases hn : n ≤ mfi M <;> simp [fi, thresholdPolicy, hH, N, S, hn]
  have hfi_le : ∀ n, n ≤ N → fi M n = M.lam ^ n / S := by
    intro n hn
    rw [hfi_eq n, if_pos hn]
  have hfi_gt : ∀ n, N < n → fi M n = 0 := by
    intro n hn
    rw [hfi_eq n, if_neg (by omega)]
  have hfi_nonneg : ∀ n, 0 ≤ fi M n := by
    intro n
    by_cases hn : n ≤ N
    · rw [hfi_le n hn]
      exact div_nonneg (pow_nonneg hlamnonneg n) hSpos.le
    · rw [hfi_gt n (by omega)]
  have hfi_support : ∀ n, n ∉ Finset.range (N + 1) → fi M n = 0 := by
    intro n hn
    exact hfi_gt n (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn)
  have hmass : ∑ n ∈ Finset.range (N + 1), fi M n = 1 := by
    calc
      ∑ n ∈ Finset.range (N + 1), fi M n =
          ∑ n ∈ Finset.range (N + 1), M.lam ^ n / S := by
        apply Finset.sum_congr rfl
        intro n hn
        exact hfi_le n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      _ = (∑ n ∈ Finset.range (N + 1), M.lam ^ n) / S :=
        (Finset.sum_div _ _ _).symm
      _ = 1 := by rw [← hS_eq, div_self hSpos.ne']
  have hsum : HasSum (fi M) 1 := by
    rw [← hmass]
    exact hasSum_sum_of_ne_finset_zero hfi_support
  have hstep : ∀ n, n < N → fi M (n + 1) = M.lam * fi M n := by
    intro n hn
    rw [hfi_le (n + 1) (by omega), hfi_le n (by omega), pow_succ]
    ring
  have hAP : fi M ∈ PiAP M := by
    refine ⟨hfi_nonneg, hsum, ?_, ?_, ?_⟩
    · intro n
      constructor
      · simpa [hH] using hfi_nonneg (n + 1)
      · by_cases hn : n < N
        · exact (hstep n hn).le
        · rw [hfi_gt (n + 1) (by omega)]
          exact mul_nonneg hlamnonneg (hfi_nonneg n)
    · apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
      intro n hn
      rw [hfi_support n hn, zero_mul]
    · apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
      intro n hn
      rw [hfi_support n hn, zero_mul]
  have hWLpos : 0 < WL M (fi M) := by
    simp only [WL, hH, zero_mul, sub_zero]
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
      rw [hfi_gt (n + 1) (by simp only [Finset.mem_range] at hn; omega), zero_mul])]
    apply Finset.sum_pos'
    · intro n hn
      exact mul_nonneg (hfi_nonneg (n + 1)) (huL_nonneg n (Finset.mem_range.mp hn))
    · refine ⟨0, Finset.mem_range.mpr hNpos, ?_⟩
      rw [hfi_le (0 + 1) (by omega)]
      exact mul_pos (div_pos (pow_pos hlampos 1) hSpos) huL0
  have hleave : leaveVal M (fi M) ≤ 0 := by
    apply tsum_nonpos
    intro n
    rcases lt_trichotomy n N with hn | hn | hn
    · rw [hstep n hn, sub_self, zero_mul]
    · subst n
      rw [hfi_gt (N + 1) (by omega), sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hlamnonneg (hfi_nonneg N)) huLN.le
    · rw [hfi_gt n hn, hfi_gt (n + 1) (by omega)]
      simp
  exact ⟨⟨hAP, hWLpos.le, hleave⟩, hWLpos⟩

#print axioms solution
