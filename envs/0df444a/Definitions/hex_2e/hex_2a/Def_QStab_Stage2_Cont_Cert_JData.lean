-- Prove2me | Definitions.hex_2e.hex_2a.Def_QStab_Stage2_Cont_Cert_JData
-- name    : QStab_Stage2_Cont_Cert_JData
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:47:17.27094+00:00
-- url     : https://prove2.me/theorems/2e2ac4d3-d061-5fd6-89b8-7ad703de601a

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_ac.hex_e1.Def_QStab_Stage2_Cont_Cert_JDataA
import Definitions.hex_96.hex_d6.Def_QStab_Stage2_Cont_Cert_JDataB

/-!
# C-B5 certificate: the `J`-table `jtab` (generated data)

`jtab : JT` (`QStab/Stage2/Cont/Cert/Iv.lean`): entries `k = 0, …, 3444` (`K = 3444`), numerators (scale `S = 2^64`)
of lower/upper bounds `lo_k ≤ S·J(t_k) ≤ hi_k` on the grid `t_k = k/4096`, built by the greedy recurrences of
`stepOK'` (generator `scratch/cb5_w5/GenJ.lean`; entries=3445 allOk=true last=(32359448883109833536, 32359450268467341542)).
Its validity `TabOK jtab` is checked by the kernel in `JCheck*.lean` and assembled in `JOk.lean`.
-/

namespace QStab.Cont.Cert

/-- The `J`-table: indices `< 1722` in `jtabA`, the others in `jtabB`. -/
def jtab : JT := .node 1722 jtabA jtabB

end QStab.Cont.Cert


