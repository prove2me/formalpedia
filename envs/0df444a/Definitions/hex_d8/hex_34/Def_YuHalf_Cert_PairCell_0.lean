-- Prove2me | Definitions.hex_d8.hex_34.Def_YuHalf_Cert_PairCell_0
-- name    : YuHalf_Cert_PairCell_0
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T14:12:24.652479+00:00
-- url     : https://prove2.me/theorems/d834b97f-0ec0-5aae-bbf5-c01b1879a695
-- title:
--   YuHalf_Cert_PairCell_0
-- statement:
--   Pair certificate of Stage B cell 0 (campaign chunk; upstream Assembly split per cell).

import Mathlib
import Definitions.hex_44.hex_03.Def_QStab_Cert_Pair_Glue_M0
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_39.hex_19.Def_QStab_Cert_Pair_Leaf
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License.  You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0  Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.  See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Pair certificate of Stage B cell 0 (campaign chunk)

The statement and proof are copied verbatim from upstream
`browse/QStab/Cert/Pair/Assembly.lean` (Apache-2.0, Google Research) so that the Lean is
known-good.  Upstream puts all ten cells in one module; its body is fifty
`simp [cell{k}, cqB]` / `norm_num` calls over 2^64-scale rationals and exceeds the
platform's 300 s compile cap (10/10 ERROR).  One cell per module keeps each body
inside the cap; a thin aggregator re-exports `pairBoxCert_cell'`.
-/

set_option autoImplicit false

namespace QStab.Cert.Pair

open QStab.Sec9

theorem pairBoxCert_M0 : PairBoxCert cell0 :=
  pairBoxCert_of_good cell0 (cqB 0) (dB 0).1 (dB 0).2 (by simp [cell0, cqB])
    (by simp [cell0, cqB]) (by simp [cell0, cqB]) (by simp [cell0, dB]; norm_num)
    (by simp [cell0, dB]; norm_num) good_M0c1 good_M0c2 good_M0c3

end QStab.Cert.Pair


