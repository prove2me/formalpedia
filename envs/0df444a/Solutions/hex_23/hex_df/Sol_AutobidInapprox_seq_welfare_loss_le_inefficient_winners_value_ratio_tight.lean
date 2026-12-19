-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_inefficient_winners_value_ratio_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:40:50.662882+00:00
-- url     : https://prove2.me/submissions/d890453e-a130-4514-ab2a-ba1f51d85146

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_f9.hex_5e.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_value_ratio_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M ρ : ℝ) (h1 : 1 ≤ ρ) (hKM : ρ ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.seqWelfare T x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * (I.optAllocWelfare - I.seqWelfare T x) =
        (ρ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + 0 else 0) := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hsp, hw, hopt, hkey⟩ :=
    welfare_loss_le_inefficient_winners_value_ratio_tight M ρ h1 hKM
  obtain ⟨hseq, -, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  refine ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, hsp, hsw.trans hw, hopt, ?_⟩
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum : ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < (fun _ => x) t i j ∧
        I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, (fun _ => x) t i j * I.val i j + 0 else 0) =
      ∑ i, (if ∃ j, 0 < x i j ∧
        I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then ∑ j, x i j * I.val i j else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x i j * I.val i j =
        ∑ j, x i j * I.val i j := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      field_simp
    have hiff : (∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)) ↔
        ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) :=
      ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩, h⟩⟩
    simp only []
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rw [hc, add_zero]
    · rfl
  rw [hsum, hsw]
  exact hkey
