-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_16
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:07.344786+00:00
-- url     : https://prove2.me/submissions/6820a41e-a0a6-4ecd-8b1d-d356d5dec340

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_22_24 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 22 24 = true := by decide +kernel

private theorem calc_cell_24_26 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 24 26 = true := by decide +kernel

private theorem calc_cell_26_28 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 26 28 = true := by decide +kernel

private theorem calc_cell_28_30 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 28 30 = true := by decide +kernel

private theorem calc_cell_30_32 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 30 32 = true := by decide +kernel

private theorem calc_cell_32_34 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 32 34 = true := by decide +kernel

private theorem calc_cell_34_36 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 34 36 = true := by decide +kernel

private theorem calc_cell_36_38 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 36 38 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 22 24 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 24 26 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 26 28 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 28 30 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 30 32 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 32 34 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 34 36 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 36 38 = true) :=
  ⟨calc_cell_22_24, calc_cell_24_26, calc_cell_26_28, calc_cell_28_30, calc_cell_30_32, calc_cell_32_34, calc_cell_34_36, calc_cell_36_38⟩
