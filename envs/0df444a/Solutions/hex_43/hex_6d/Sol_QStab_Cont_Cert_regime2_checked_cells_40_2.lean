-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_40
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.170252+00:00
-- url     : https://prove2.me/submissions/93c42f1e-40dc-4379-a4ba-1e390fb1ca9d

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 70 72 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 72 74 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 74 76 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 76 78 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 78 80 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 80 82 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 82 84 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 84 86 = true) := by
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
