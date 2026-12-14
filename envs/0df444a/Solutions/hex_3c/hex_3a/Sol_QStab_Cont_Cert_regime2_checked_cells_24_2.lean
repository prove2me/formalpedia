-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_24
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.073326+00:00
-- url     : https://prove2.me/submissions/44d778ce-d02c-4455-aa62-2cb7e84c0f81

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 38 40 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 40 42 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 42 44 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 44 46 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 46 48 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 48 50 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 50 52 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 52 54 = true) := by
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
