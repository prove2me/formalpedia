-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_overbidders_welfare_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:34:03.044487+00:00
-- url     : https://prove2.me/submissions/cd476c6e-2802-4530-9af1-dea167e2c69a

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_a1.hex_b4.Thm_AutobidInapprox_welfare_loss_le_overbidders_welfare_sharp
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM1 : 1 < M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < m t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + 0 else 0) = 1 ∧
      I.optAllocWelfare - I.seqWelfare T x = 1 - 1 / M := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hov, hloss⟩ := welfare_loss_le_overbidders_welfare_sharp M hM1
  obtain ⟨hseq, -, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  refine ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, ?_, by rw [hsw]; exact hloss⟩
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < (fun _ => m) t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, (fun _ => x) t i j * I.val i j + 0
        else 0) = ∑ i, (if 1 < m i then ∑ j, x i j * I.val i j else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x i j * I.val i j =
        ∑ j, x i j * I.val i j := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      field_simp
    have hiff : (∃ t ∈ Finset.Icc 1 T, 1 < m i) ↔ 1 < m i :=
      ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩, h⟩⟩
    simp only []
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rw [hc, add_zero]
    · rfl
  rw [hsum, hov]
