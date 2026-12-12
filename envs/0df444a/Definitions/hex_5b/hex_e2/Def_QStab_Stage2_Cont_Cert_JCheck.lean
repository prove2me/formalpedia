-- Prove2me | Definitions.hex_5b.hex_e2.Def_QStab_Stage2_Cont_Cert_JCheck
-- name    : QStab_Stage2_Cont_Cert_JCheck
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:47:47.921393+00:00
-- url     : https://prove2.me/theorems/5be2717a-11e2-5cac-822a-850533880d3a

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_2e.hex_2a.Def_QStab_Stage2_Cont_Cert_JData

/-!
# C-B5 certificate: kernel check of the `J`-table (core only, no Mathlib)

`tabOK jtab n k (eI (pt (gridN k))) = true` for the six chunks `[574 i, 574 (i + 1))`, `i = 0, …, 5`, covering
all steps `k < K = 3444` of `stepOK` (midpoint lower / trapezoid upper increments of the `J`-table,
`QStab/Stage2/Cont/Cert/Iv.lean`). Each theorem is checked by kernel evaluation (`decide +kernel`, ≈ 5 s and
≈ 0.5 GB each). Soundness: `stepOK_of_tabOK` and `TabOK` (`FSound.lean`), assembled in `JOk.lean`.
-/

namespace QStab.Cont.Cert

open Iv

theorem jcheck_0 : tabOK jtab 574 0 (eI (pt (gridN 0))) = true := by decide +kernel

theorem jcheck_1 : tabOK jtab 574 574 (eI (pt (gridN 574))) = true := by decide +kernel

theorem jcheck_2 : tabOK jtab 574 1148 (eI (pt (gridN 1148))) = true := by decide +kernel

theorem jcheck_3 : tabOK jtab 574 1722 (eI (pt (gridN 1722))) = true := by decide +kernel

theorem jcheck_4 : tabOK jtab 574 2296 (eI (pt (gridN 2296))) = true := by decide +kernel

theorem jcheck_5 : tabOK jtab 574 2870 (eI (pt (gridN 2870))) = true := by decide +kernel

end QStab.Cont.Cert


