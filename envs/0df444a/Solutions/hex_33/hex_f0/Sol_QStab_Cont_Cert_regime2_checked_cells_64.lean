-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_64
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:21.718734+00:00
-- url     : https://prove2.me/submissions/ae8dcb35-a02e-4773-8745-3f7b0a2253c3

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_120_124 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 120 124 = true := by decide +kernel

private theorem calc_cell_124_128 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 124 128 = true := by decide +kernel

private theorem calc_cell_128_132 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 128 132 = true := by decide +kernel

private theorem calc_cell_132_136 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 132 136 = true := by decide +kernel

private theorem calc_cell_136_140 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 136 140 = true := by decide +kernel

private theorem calc_cell_140_144 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 140 144 = true := by decide +kernel

private theorem calc_cell_144_148 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 144 148 = true := by decide +kernel

private theorem calc_cell_148_152 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 148 152 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 120 124 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 124 128 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 128 132 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 132 136 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 136 140 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 140 144 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 144 148 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 148 152 = true) :=
  ⟨calc_cell_120_124, calc_cell_124_128, calc_cell_128_132, calc_cell_132_136, calc_cell_136_140, calc_cell_140_144, calc_cell_144_148, calc_cell_148_152⟩
