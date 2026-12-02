-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_0_2047
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:54:16.816137+00:00
-- url     : https://prove2.me/submissions/8246d62b-b8c4-4cdf-93e4-3a6a0ed21bf4

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 0=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 64=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 128=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 192=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 256=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 320=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 384=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 448=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 512=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 576=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 640=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 704=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 768=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 832=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 896=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 960=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 1024=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 1088=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 1152=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 1216=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 1280=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 1344=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 1408=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 1472=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 1536=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 1600=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 1664=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 1728=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 1792=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 1856=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 1920=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 1984=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 0=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
