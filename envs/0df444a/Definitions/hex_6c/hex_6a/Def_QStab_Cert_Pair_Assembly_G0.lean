-- Prove2me | Definitions.hex_6c.hex_6a.Def_QStab_Cert_Pair_Assembly_G0
-- name    : QStab_Cert_Pair_Assembly_G0
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T16:56:40.195903+00:00
-- url     : https://prove2.me/theorems/6c6a009b-1517-556d-8605-7deff69f02d3

import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_44.hex_03.Def_QStab_Cert_Pair_Glue_M0
import Definitions.hex_d1.hex_54.Def_QStab_Cert_Pair_Glue_M1
/-!
# `QStab.Cert.Pair`: pair certificates for Stage B cells 0, 1

Reduced port of `Definitions.Def_QStab_Cert_Pair_Assembly`: only the `pairBoxCert_M` cell theorems for cells 0, 1 are kept here, so that no single module has to elaborate all ten heavy `simp`/`norm_num` certificates at once (the platform caps a single module elaboration at 300 s). The bodies below are byte-identical to the upstream ones.
-/

set_option autoImplicit false

namespace QStab.Cert.Pair

open QStab.Sec9

/-- Pair certificate of cell 0. -/
theorem pairBoxCert_M0 : PairBoxCert cell0 :=
  pairBoxCert_of_good cell0 (cqB 0) (dB 0).1 (dB 0).2 (by simp [cell0, cqB])
    (by simp [cell0, cqB]) (by simp [cell0, cqB]) (by simp [cell0, dB]; norm_num)
    (by simp [cell0, dB]; norm_num) good_M0c1 good_M0c2 good_M0c3

/-- Pair certificate of cell 1. -/
theorem pairBoxCert_M1 : PairBoxCert cell1 :=
  pairBoxCert_of_good cell1 (cqB 1) (dB 1).1 (dB 1).2 (by simp [cell1, cqB])
    (by simp [cell1, cqB]) (by simp [cell1, cqB]) (by simp [cell1, dB]; norm_num)
    (by simp [cell1, dB]; norm_num) good_M1c1 good_M1c2 good_M1c3

end QStab.Cert.Pair


