-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:02.630597+00:00
-- url     : https://prove2.me/submissions/e7997917-2880-4fb1-aee0-fd66a18e59ee

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_0_1 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 0 1 = true := by decide +kernel

private theorem calc_cell_1_2 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 1 2 = true := by decide +kernel

private theorem calc_cell_2_3 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 2 3 = true := by decide +kernel

private theorem calc_cell_3_4 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 3 4 = true := by decide +kernel

private theorem calc_cell_4_5 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 4 5 = true := by decide +kernel

private theorem calc_cell_5_6 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 5 6 = true := by decide +kernel

private theorem calc_cell_6_7 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 6 7 = true := by decide +kernel

private theorem calc_cell_7_8 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 7 8 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 0 1 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 1 2 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 2 3 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 3 4 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 4 5 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 5 6 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 6 7 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 7 8 = true) :=
  ⟨calc_cell_0_1, calc_cell_1_2, calc_cell_2_3, calc_cell_3_4, calc_cell_4_5, calc_cell_5_6, calc_cell_6_7, calc_cell_7_8⟩
