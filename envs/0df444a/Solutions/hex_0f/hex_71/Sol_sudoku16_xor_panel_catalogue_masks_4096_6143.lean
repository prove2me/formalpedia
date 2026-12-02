-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_4096_6143
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:58:21.321843+00:00
-- url     : https://prove2.me/submissions/25400140-04b1-46d4-8041-91d10c25ef38

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 4096=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 4160=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 4224=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 4288=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 4352=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 4416=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 4480=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 4544=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 4608=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 4672=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 4736=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 4800=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 4864=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 4928=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 4992=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 5056=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 5120=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 5184=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 5248=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 5312=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 5376=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 5440=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 5504=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 5568=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 5632=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 5696=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 5760=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 5824=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 5888=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 5952=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 6016=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 6080=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 4096=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
