-- Prove2me | Definitions.hex_0f.hex_6a.Def_QStab_Cert_Pair_Assembly_G1
-- name    : QStab_Cert_Pair_Assembly_G1
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T16:59:50.415667+00:00
-- url     : https://prove2.me/theorems/0f6a386c-6b97-5033-aa37-b7494b37d297

import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_d7.hex_08.Def_QStab_Cert_Pair_Glue_M2
import Definitions.hex_d3.hex_d8.Def_QStab_Cert_Pair_Glue_M3
/-!
# `QStab.Cert.Pair`: pair certificates for Stage B cells 2, 3

Reduced port of `Definitions.Def_QStab_Cert_Pair_Assembly`: only the `pairBoxCert_M` cell theorems for cells 2, 3 are kept here, so that no single module has to elaborate all ten heavy `simp`/`norm_num` certificates at once (the platform caps a single module elaboration at 300 s). The bodies below are byte-identical to the upstream ones.
-/

set_option autoImplicit false

namespace QStab.Cert.Pair

open QStab.Sec9

/-- Pair certificate of cell 2. -/
theorem pairBoxCert_M2 : PairBoxCert cell2 :=
  pairBoxCert_of_good cell2 (cqB 2) (dB 2).1 (dB 2).2 (by simp [cell2, cqB])
    (by simp [cell2, cqB]) (by simp [cell2, cqB]) (by simp [cell2, dB]; norm_num)
    (by simp [cell2, dB]; norm_num) good_M2c1 good_M2c2 good_M2c3

/-- Pair certificate of cell 3. -/
theorem pairBoxCert_M3 : PairBoxCert cell3 :=
  pairBoxCert_of_good cell3 (cqB 3) (dB 3).1 (dB 3).2 (by simp [cell3, cqB])
    (by simp [cell3, cqB]) (by simp [cell3, cqB]) (by simp [cell3, dB]; norm_num)
    (by simp [cell3, dB]; norm_num) good_M3c1 good_M3c2 good_M3c3

end QStab.Cert.Pair


