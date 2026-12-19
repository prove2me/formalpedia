-- Prove2me | Definitions.hex_11.hex_e2.Def_QStab_Cert_Pair_Assembly
-- name    : QStab_Cert_Pair_Assembly
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T09:23:53.464952+00:00
-- url     : https://prove2.me/theorems/11e2d0fb-597a-5042-9588-78bfb43fd869

import Definitions.hex_ba.hex_44.Def_QStab_Cert_Pair_Cell_M0
import Definitions.hex_ff.hex_01.Def_QStab_Cert_Pair_Cell_M1
import Definitions.hex_a5.hex_f3.Def_QStab_Cert_Pair_Cell_M2
import Definitions.hex_b5.hex_f3.Def_QStab_Cert_Pair_Cell_M3
import Definitions.hex_4e.hex_2f.Def_QStab_Cert_Pair_Cell_M4
import Definitions.hex_42.hex_33.Def_QStab_Cert_Pair_Cell_M5
import Definitions.hex_cb.hex_ed.Def_QStab_Cert_Pair_Cell_M6
import Definitions.hex_9a.hex_56.Def_QStab_Cert_Pair_Cell_M7
import Definitions.hex_fb.hex_f8.Def_QStab_Cert_Pair_Cell_M8
import Definitions.hex_49.hex_09.Def_QStab_Cert_Pair_Cell_M9
/-!
# `QStab.Cert.Pair`: the ten Stage B cell certificates, assembled

Reduced port of `Definitions.Def_QStab_Cert_Pair_Assembly`: the ten heavy `pairBoxCert_M0..M9` certificates now live in the ten single-cell modules `QStab_Cert_Pair_Cell_M0..M9` (cells 0-4 were already published by an earlier campaign, cells 5-9 are new); this module only assembles them into `QStab.Cert.Pair.pairBoxCert_cell'` and `QStab.Sec9.pairBoxCert_cell`. The bodies below are byte-identical to the upstream ones.
-/

set_option autoImplicit false

namespace QStab.Cert.Pair

open QStab.Sec9

/-- The pair certificate for the ten Stage B cells (target of C-B1; same statement as
`QStab.Sec9.pairBoxCert_cell`). -/
theorem pairBoxCert_cell' (k : Fin 10) : PairBoxCert (cell k) := by
  fin_cases k
  · exact pairBoxCert_M0
  · exact pairBoxCert_M1
  · exact pairBoxCert_M2
  · exact pairBoxCert_M3
  · exact pairBoxCert_M4
  · exact pairBoxCert_M5
  · exact pairBoxCert_M6
  · exact pairBoxCert_M7
  · exact pairBoxCert_M8
  · exact pairBoxCert_M9

end QStab.Cert.Pair

namespace QStab.Sec9

/-- **Pair certificate C-B1** ((M) Remark 9.8, l. 2711-2880; (C) Prop. `induction`, l. 452-462; `induction.py`,
`verify_pair`, l. 187-238): `PairBoxCert (cell k)` for each of the ten Stage B cells, by the kernel-checked
split-tree certificate (`QStab.Cert.Pair.pairBoxCert_cell'`). Moved here from `Stage2/PairReduction.lean`
(statement unchanged). -/
theorem pairBoxCert_cell (k : Fin 10) : PairBoxCert (cell k) := QStab.Cert.Pair.pairBoxCert_cell' k

end QStab.Sec9


