-- Prove2me | Definitions.hex_fb.hex_fc.Def_YuHalf_Cert_PairCell_1
-- name    : YuHalf_Cert_PairCell_1
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T14:17:03.225191+00:00
-- url     : https://prove2.me/theorems/fbfcdf22-87d4-5f86-bdfa-1ab0551724f8
-- title:
--   YuHalf_Cert_PairCell_1
-- statement:
--   Pair certificate of Stage B cell 1 (campaign chunk; upstream Assembly split per cell).

import Mathlib
import Definitions.hex_d1.hex_54.Def_QStab_Cert_Pair_Glue_M1
import Definitions.hex_7a.hex_98.Def_QStab_Cert_Pair_LeafSound
import Definitions.hex_39.hex_19.Def_QStab_Cert_Pair_Leaf
import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License.  You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0  Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.  See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Pair certificate of Stage B cell 1 (campaign chunk)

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

theorem pairBoxCert_M1 : PairBoxCert cell1 :=
  pairBoxCert_of_good cell1 (cqB 1) (dB 1).1 (dB 1).2 (by simp [cell1, cqB])
    (by simp [cell1, cqB]) (by simp [cell1, cqB]) (by simp [cell1, dB]; norm_num)
    (by simp [cell1, dB]; norm_num) good_M1c1 good_M1c2 good_M1c3

end QStab.Cert.Pair


