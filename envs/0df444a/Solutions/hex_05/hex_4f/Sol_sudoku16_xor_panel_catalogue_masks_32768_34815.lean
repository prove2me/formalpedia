-- Prove2me | solution 1 for sudoku16_xor_panel_catalogue_masks_32768_34815
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:35:15.645065+00:00
-- url     : https://prove2.me/submissions/f3ea8385-d164-41e9-b04e-1a351634999b

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private theorem verified0 : sudoku16_xor_panel_catalogue_scan 6 32768=true := by decide +kernel
private theorem verified1 : sudoku16_xor_panel_catalogue_scan 6 32832=true := by decide +kernel
private theorem verified2 : sudoku16_xor_panel_catalogue_scan 6 32896=true := by decide +kernel
private theorem verified3 : sudoku16_xor_panel_catalogue_scan 6 32960=true := by decide +kernel
private theorem verified4 : sudoku16_xor_panel_catalogue_scan 6 33024=true := by decide +kernel
private theorem verified5 : sudoku16_xor_panel_catalogue_scan 6 33088=true := by decide +kernel
private theorem verified6 : sudoku16_xor_panel_catalogue_scan 6 33152=true := by decide +kernel
private theorem verified7 : sudoku16_xor_panel_catalogue_scan 6 33216=true := by decide +kernel
private theorem verified8 : sudoku16_xor_panel_catalogue_scan 6 33280=true := by decide +kernel
private theorem verified9 : sudoku16_xor_panel_catalogue_scan 6 33344=true := by decide +kernel
private theorem verified10 : sudoku16_xor_panel_catalogue_scan 6 33408=true := by decide +kernel
private theorem verified11 : sudoku16_xor_panel_catalogue_scan 6 33472=true := by decide +kernel
private theorem verified12 : sudoku16_xor_panel_catalogue_scan 6 33536=true := by decide +kernel
private theorem verified13 : sudoku16_xor_panel_catalogue_scan 6 33600=true := by decide +kernel
private theorem verified14 : sudoku16_xor_panel_catalogue_scan 6 33664=true := by decide +kernel
private theorem verified15 : sudoku16_xor_panel_catalogue_scan 6 33728=true := by decide +kernel
private theorem verified16 : sudoku16_xor_panel_catalogue_scan 6 33792=true := by decide +kernel
private theorem verified17 : sudoku16_xor_panel_catalogue_scan 6 33856=true := by decide +kernel
private theorem verified18 : sudoku16_xor_panel_catalogue_scan 6 33920=true := by decide +kernel
private theorem verified19 : sudoku16_xor_panel_catalogue_scan 6 33984=true := by decide +kernel
private theorem verified20 : sudoku16_xor_panel_catalogue_scan 6 34048=true := by decide +kernel
private theorem verified21 : sudoku16_xor_panel_catalogue_scan 6 34112=true := by decide +kernel
private theorem verified22 : sudoku16_xor_panel_catalogue_scan 6 34176=true := by decide +kernel
private theorem verified23 : sudoku16_xor_panel_catalogue_scan 6 34240=true := by decide +kernel
private theorem verified24 : sudoku16_xor_panel_catalogue_scan 6 34304=true := by decide +kernel
private theorem verified25 : sudoku16_xor_panel_catalogue_scan 6 34368=true := by decide +kernel
private theorem verified26 : sudoku16_xor_panel_catalogue_scan 6 34432=true := by decide +kernel
private theorem verified27 : sudoku16_xor_panel_catalogue_scan 6 34496=true := by decide +kernel
private theorem verified28 : sudoku16_xor_panel_catalogue_scan 6 34560=true := by decide +kernel
private theorem verified29 : sudoku16_xor_panel_catalogue_scan 6 34624=true := by decide +kernel
private theorem verified30 : sudoku16_xor_panel_catalogue_scan 6 34688=true := by decide +kernel
private theorem verified31 : sudoku16_xor_panel_catalogue_scan 6 34752=true := by decide +kernel
theorem solution : sudoku16_xor_panel_catalogue_scan 11 32768=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified0,verified1⟩),(Bool.and_eq_true_iff.mpr ⟨verified2,verified3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified4,verified5⟩),(Bool.and_eq_true_iff.mpr ⟨verified6,verified7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified8,verified9⟩),(Bool.and_eq_true_iff.mpr ⟨verified10,verified11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified12,verified13⟩),(Bool.and_eq_true_iff.mpr ⟨verified14,verified15⟩)⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified16,verified17⟩),(Bool.and_eq_true_iff.mpr ⟨verified18,verified19⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified20,verified21⟩),(Bool.and_eq_true_iff.mpr ⟨verified22,verified23⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified24,verified25⟩),(Bool.and_eq_true_iff.mpr ⟨verified26,verified27⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨verified28,verified29⟩),(Bool.and_eq_true_iff.mpr ⟨verified30,verified31⟩)⟩)⟩)⟩)⟩)
#print axioms solution
