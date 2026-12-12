-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_24
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:09.54442+00:00
-- url     : https://prove2.me/submissions/e469779b-4113-4ed7-96dc-cd34b4e6ace8

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_38_40 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 38 40 = true := by decide +kernel

private theorem calc_cell_40_42 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 40 42 = true := by decide +kernel

private theorem calc_cell_42_44 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 42 44 = true := by decide +kernel

private theorem calc_cell_44_46 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 44 46 = true := by decide +kernel

private theorem calc_cell_46_48 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 46 48 = true := by decide +kernel

private theorem calc_cell_48_50 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 48 50 = true := by decide +kernel

private theorem calc_cell_50_52 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 50 52 = true := by decide +kernel

private theorem calc_cell_52_54 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 52 54 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 38 40 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 40 42 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 42 44 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 44 46 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 46 48 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 48 50 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 50 52 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 52 54 = true) :=
  ⟨calc_cell_38_40, calc_cell_40_42, calc_cell_42_44, calc_cell_44_46, calc_cell_46_48, calc_cell_48_50, calc_cell_50_52, calc_cell_52_54⟩
