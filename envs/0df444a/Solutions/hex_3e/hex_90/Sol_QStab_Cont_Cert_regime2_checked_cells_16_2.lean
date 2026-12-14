-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.175948+00:00
-- url     : https://prove2.me/submissions/4e5f0248-c739-458e-85b1-37eba80b4a82

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 22 24 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 24 26 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 26 28 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 28 30 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 30 32 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 32 34 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 34 36 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 36 38 = true) := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | omega
  | (intro j; first | decide | rfl)
  | (simp; first | rfl | decide | norm_num | omega)
  | grind
  | aesop
