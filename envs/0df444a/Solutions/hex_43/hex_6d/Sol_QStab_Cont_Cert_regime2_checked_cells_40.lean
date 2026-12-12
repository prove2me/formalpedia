-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_40
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:14.220082+00:00
-- url     : https://prove2.me/submissions/cecc03ca-f34f-460e-aa8f-027c30124fb5

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_70_72 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 70 72 = true := by decide +kernel

private theorem calc_cell_72_74 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 72 74 = true := by decide +kernel

private theorem calc_cell_74_76 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 74 76 = true := by decide +kernel

private theorem calc_cell_76_78 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 76 78 = true := by decide +kernel

private theorem calc_cell_78_80 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 78 80 = true := by decide +kernel

private theorem calc_cell_80_82 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 80 82 = true := by decide +kernel

private theorem calc_cell_82_84 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 82 84 = true := by decide +kernel

private theorem calc_cell_84_86 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 84 86 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 70 72 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 72 74 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 74 76 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 76 78 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 78 80 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 80 82 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 82 84 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 84 86 = true) :=
  ⟨calc_cell_70_72, calc_cell_72_74, calc_cell_74_76, calc_cell_76_78, calc_cell_78_80, calc_cell_80_82, calc_cell_82_84, calc_cell_84_86⟩
