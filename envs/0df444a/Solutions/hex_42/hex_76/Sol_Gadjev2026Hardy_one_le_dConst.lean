-- Prove2me | solution 1 for Gadjev2026Hardy.one_le_dConst
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:26:29.421874+00:00
-- url     : https://prove2.me/submissions/0bb83128-8715-4326-885f-6ae8c17568a5

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib
open Gadjev2026Hardy

open Finset Real Filter

theorem solution {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ dConst p n := by
  have hn_mem : IsHardyConst p n n := by
    intro a ha
    unfold hardyLHS powSum
    have hP : 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k ^ p := Finset.sum_nonneg (fun k _ => Real.rpow_nonneg (ha k) _)
    have key : ∀ k ∈ Finset.Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, a j) ^ p ≤ ∑ k ∈ Finset.Icc 1 n, a k ^ p := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
      have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.Icc 1 k) (fun _ => 1 / (k:ℝ)) a
        (fun _ _ => by positivity) (by simp; field_simp) (fun j _ => ha j) hp
      rw [Finset.mul_sum]
      refine hJ.trans ?_
      rw [← Finset.mul_sum]
      have hsub : ∑ j ∈ Finset.Icc 1 k, a j ^ p ≤ ∑ j ∈ Finset.Icc 1 n, a j ^ p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hkn)
          (fun j _ _ => Real.rpow_nonneg (ha j) _)
      have hs0 : 0 ≤ ∑ j ∈ Finset.Icc 1 k, a j ^ p := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (ha j) _)
      have h1k : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk1
      nlinarith
    calc ∑ k ∈ Finset.Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, a j) ^ p
        ≤ ∑ k ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, a k ^ p := Finset.sum_le_sum key
      _ = (n:ℝ) * ∑ k ∈ Finset.Icc 1 n, a k ^ p := by simp
  unfold dConst
  apply le_csInf ⟨(n:ℝ), hn_mem⟩
  intro e he
  classical
  have hp0 : 0 < p := by linarith
  have h := he (fun k => if k = 1 then 1 else 0) (fun k => by split_ifs <;> norm_num)
  have hpow : powSum p n (fun k => if k = 1 then 1 else 0) = 1 := by
    unfold powSum
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb, Real.zero_rpow hp0.ne']
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h1
  have hlhs : 1 ≤ hardyLHS p n (fun k => if k = 1 then 1 else 0) := by
    unfold hardyLHS
    have hnn : ∀ k ∈ Finset.Icc 1 n, 0 ≤ ((1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, (fun k => if k = 1 then (1:ℝ) else 0) j) ^ p := by
      intro k _
      apply Real.rpow_nonneg
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)
    have := Finset.single_le_sum hnn (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    simp at this ⊢
    linarith
  rw [hpow] at h; linarith


