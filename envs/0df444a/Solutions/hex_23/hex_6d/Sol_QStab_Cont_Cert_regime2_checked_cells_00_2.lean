-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.124134+00:00
-- url     : https://prove2.me/submissions/af6518d0-2d99-4722-b733-5bc9c9f55ef1

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 0 1 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 1 2 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 2 3 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 3 4 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 4 5 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 5 6 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 6 7 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 7 8 = true) := by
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
