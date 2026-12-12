-- Prove2me | Definitions.hex_c6.hex_ab.Def_QStab_Stage2_Cont_Cert_JOk
-- name    : QStab_Stage2_Cont_Cert_JOk
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:52:55.965681+00:00
-- url     : https://prove2.me/theorems/c6abd328-1522-59cf-9f4d-315ab54bf43e

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_d9.hex_e9.Def_QStab_Stage2_Cont_Cert_FSound
import Definitions.hex_5b.hex_e2.Def_QStab_Stage2_Cont_Cert_JCheck

/-!
# C-B5 certificate: validity of the `J`-table

`jtab_ok : TabOK jtab`: every step `k < K = 3444` of the `J`-table `jtab` (`JData.lean`) passes `stepOK`, from the
six kernel-checked chunks of `JCheck.lean` via `stepOK_of_tabOK` (`FSound.lean`). Consequently
`mem_FI jtab_ok` and `mem_FsupI jtab_ok` enclose `F(x)` and `F(1)` (`(M)` Lemma 10.3, `(C)` l. 518–529).

This file contains no `sorry`.
-/

namespace QStab.Cont.Cert

/-- The `J`-table `jtab` is valid. -/
theorem jtab_ok : TabOK jtab := by
  intro k hk
  have hk' : k < 3444 := hk
  rcases (show k < 574 ∨ (574 ≤ k ∧ k < 1148) ∨ (1148 ≤ k ∧ k < 1722) ∨ (1722 ≤ k ∧ k < 2296) ∨
      (2296 ≤ k ∧ k < 2870) ∨ (2870 ≤ k ∧ k < 3444) by omega) with h | h | h | h | h | h
  · exact stepOK_of_tabOK jcheck_0 k (Nat.zero_le k) (by omega)
  · exact stepOK_of_tabOK jcheck_1 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_2 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_3 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_4 k h.1 (by omega)
  · exact stepOK_of_tabOK jcheck_5 k h.1 (by omega)

end QStab.Cont.Cert


