-- Prove2me | Definitions.hex_cb.hex_ed.Def_QStab_Cert_Pair_Cell_M6
-- name    : QStab_Cert_Pair_Cell_M6
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T18:45:11.132455+00:00
-- url     : https://prove2.me/theorems/cbed25ef-3dcb-5d33-8d38-0c418eaf4dfb

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Definitions.hex_30.hex_74.Def_QStab_Cert_Pair_Glue_M6

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B1 assembly: the pair certificate for the ten Stage B cells

`pairBoxCert_cell' k : QStab.Sec9.PairBoxCert (QStab.Sec9.cell k)` for every `k : Fin 10` ((M) Lemma 9.7,
Remark 9.8; (C) Prop. `induction`; `refs/check/programs/induction.py`, `verify_pair`, l. 187-238).

For each cell `k` and case `i`, `good_M{k}c{i}` (in `QStab/Cert/Pair/Glue/M{k}.lean`, generated) states that both
expressions of the Stage B evaluator `evBi (cqB k)` are positive on the real box of the root box `rootB12 k` /
`rootB3 k`; it is assembled from the kernel-checked subtree theorems of `QStab/Cert/Pair/Data/` by
`checkTree_sound` (soundness of the leaf test and coverage of every split) and `good_of_halves`.
`pairBoxCert_of_good` converts this into `PairBoxCert`: the evaluator at `realArith` is `pair1R`/`pair2R`/`pair3R`
of the cell (the cell parameters agree with `cqB k` as real numbers), and the root boxes contain the closed boxes
`InBox12`/`InBox3` (the `δ`-range `[d₀, d₁]` of the cell is exactly `[lo₂, lo₂ + 2h₂] / 2⁶⁴` with `(lo₂, h₂) = dB k`).
-/

set_option autoImplicit false

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## The ten Stage B cells -/

/-- Pair certificate of cell 6. -/
theorem pairBoxCert_M6 : PairBoxCert cell6 :=
  pairBoxCert_of_good cell6 (cqB 6) (dB 6).1 (dB 6).2 (by simp [cell6, cqB])
    (by simp [cell6, cqB]) (by simp [cell6, cqB]) (by simp [cell6, dB]; norm_num)
    (by simp [cell6, dB]; norm_num) good_M6c1 good_M6c2 good_M6c3
end QStab.Cert.Pair


