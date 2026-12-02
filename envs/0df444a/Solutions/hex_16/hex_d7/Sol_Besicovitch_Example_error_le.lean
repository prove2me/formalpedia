-- Prove2me | solution 1 for Besicovitch.Example.error_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:15.10616+00:00
-- url     : https://prove2.me/submissions/f87e1f7d-8561-4bc3-a508-c3d84fe1cf30

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
public import Theorems.hex_88.hex_49.Thm_Besicovitch_Example_cellLength_succ_eq
public import Theorems.hex_ce.hex_3b.Thm_Besicovitch_Example_cellLength_le_one
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_ed.hex_91.Thm_Besicovitch_Example_margin_le_half


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ} (hL : 0 ≤ L) (M : ℕ) :
    (1 / cellLength M + 1) * margin L (M + 1) ≤ (1 / 2) ^ (M + 1) := by
  have hpos := cellLength_pos M
  have hle1 := cellLength_le_one M
  have hμ := margin_le_half hL (Nat.le_add_left 1 M)
  rw [cellLength_succ_eq] at hμ
  have h1 : (1 / cellLength M + 1) * margin L (M + 1) ≤
      (1 / cellLength M + 1) * (cellLength M * (1 / 2) ^ (2 * M + 1) / 2) :=
    mul_le_mul_of_nonneg_left hμ (by positivity)
  have h2 : (1 / cellLength M + 1) * (cellLength M * (1 / 2) ^ (2 * M + 1) / 2) =
      (1 + cellLength M) / 2 * (1 / 2) ^ (2 * M + 1) := by
    field_simp
  have h3 : (1 + cellLength M) / 2 ≤ 1 := by linarith
  have h4 : ((1 : ℝ) / 2) ^ (2 * M + 1) ≤ (1 / 2) ^ (M + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h5 : (0 : ℝ) ≤ (1 / 2) ^ (2 * M + 1) := by positivity
  calc (1 / cellLength M + 1) * margin L (M + 1)
      ≤ (1 / cellLength M + 1) * (cellLength M * (1 / 2) ^ (2 * M + 1) / 2) := h1
    _ = (1 + cellLength M) / 2 * (1 / 2) ^ (2 * M + 1) := h2
    _ ≤ 1 * (1 / 2) ^ (2 * M + 1) := mul_le_mul_of_nonneg_right h3 h5
    _ ≤ (1 / 2) ^ (M + 1) := by rw [one_mul]; exact h4
end Besicovitch.Example
