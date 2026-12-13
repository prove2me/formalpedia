-- Prove2me | solution 1 for Zhang2026SptLpt.one_le_LF
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:23:22.684477+00:00
-- url     : https://prove2.me/submissions/7508ef1d-9863-4092-b1ac-081998998440

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib
open Zhang2026SptLpt

open Finset Filter Topology

theorem solution {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hh : 1 ≤ h) (hhm : h < m)
    (hs : ∀ i, 0 < s i) : 1 ≤ LF s h hh hhm := by
  classical
  set T := ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i with hT
  have hT0 : 0 < T := by
    apply Finset.sum_pos (fun i _ => hs i)
    exact ⟨⟨0, by omega⟩, by simp; omega⟩
  have hsh : 0 < s ⟨h - 1, by omega⟩ := hs _
  have hall : 0 ≤ ∑ i, s i := Finset.sum_nonneg (fun i _ => (hs i).le)
  apply le_csSup
  · refine ⟨1 + (∑ i, s i) / T, ?_⟩
    rintro R ⟨p, b, h1, h2, hp0, hp1, hR⟩
    have hb : 0 ≤ ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i :=
      Finset.sum_nonneg (fun i hi => le_trans hp0 (h2 i (Finset.mem_filter.mp hi).2).1)
    have hq : p / s ⟨h - 1, by omega⟩ ≤ 1 := (div_le_one hsh).mpr hp1
    have : T * (R - 1) ≤ ∑ i, s i := by nlinarith
    rw [← sub_le_iff_le_add', le_div_iff₀ hT0]; linarith
  · refine ⟨0, fun i => s i, ?_, ?_, le_rfl, hsh.le, le_rfl⟩
    · have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun i : Fin m => (i : ℕ) < h) s
      have : ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), s i = ∑ i ∈ univ.filter (fun i : Fin m => ¬ (i : ℕ) < h), s i := by
        apply Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
      rw [this]; simp only [zero_div, sub_zero, mul_one, add_zero]; linarith
    · intro i _; refine ⟨(hs i).le, by simp, le_rfl⟩


