-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_table
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:00.223614+00:00
-- url     : https://prove2.me/submissions/86e5edce-b2ef-462f-be32-664a577a90a7

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_jcheck_0 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 0 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 0))) = true := by decide +kernel

private theorem calc_jcheck_1 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 574 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 574))) = true := by decide +kernel

private theorem calc_jcheck_2 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1148 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1148))) = true := by decide +kernel

private theorem calc_jcheck_3 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1722 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1722))) = true := by decide +kernel

private theorem calc_jcheck_4 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2296 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2296))) = true := by decide +kernel

private theorem calc_jcheck_5 : QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2870 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2870))) = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 0 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 0))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 574 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 574))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1148 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1148))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1722 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1722))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2296 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2296))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2870 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2870))) = true) :=
  ⟨calc_jcheck_0, calc_jcheck_1, calc_jcheck_2, calc_jcheck_3, calc_jcheck_4, calc_jcheck_5⟩
