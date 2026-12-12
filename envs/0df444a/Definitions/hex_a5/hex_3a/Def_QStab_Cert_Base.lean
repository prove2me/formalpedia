-- Prove2me | Definitions.hex_a5.hex_3a.Def_QStab_Cert_Base
-- name    : QStab_Cert_Base
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:56:28.440647+00:00
-- url     : https://prove2.me/theorems/a53a1564-9eae-5e60-8b8f-b90282051676

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_aa.hex_22.Def_QStab_Stage2_Conditions
import Definitions.hex_2b.hex_d3.Def_QStab_Cert_Linkage
import Definitions.hex_88.hex_11.Def_QStab_Cert_BaseCells
import Definitions.hex_41.hex_88.Def_QStab_Cert_BaseBridge

/-!
# Certificate interface for the three-coordinate base case (S4) ((M) Section 9.7.3, Lemma 9.11, Remark 9.12)

For each of the ten cells `cell k`, the interval certificate (target of task C-B3; `induction.py`, `base`,
l. 352-379) certifies `baseReduced_cell`: for every `r ∈ [r₀, r₁]` and each of the seven representative
functions on `{-1, 1}³` (the six biased up-sets and `Maj₃`), `E G((1 + T_ρ f)/2) > (r - 1) B̂(E f)`.
Combined with (M) Lemma 9.11 (`baseCase_of_reduced`), this yields `baseCase_cell : BaseCase (cell k)` ((S4)).

Proof of `baseReduced_cell` (task C-B3): the gap `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)` is the generic formula
`QStab.Sec9.CB3.baseGap` (`QStab/Cert/BaseExpr.lean`) at the real arithmetic (`QStab/Cert/BaseBridge.lean`,
`baseGap_real_eq`), and it is positive on every cell by kernel-checked interval certificates
(`QStab/Cert/BaseIv.lean`, `BaseData0..9.lean`, soundness `BaseSound.lean`, assembly `BaseCells.lean`, `gapPos`).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 3050-3148.
* `refs/check/corrections_and_improvements.tex` lines 477-482.
* `refs/check/programs/induction.py` lines 346-379.
-/

namespace QStab.Sec9

universe u

/-- **Reduced base-case certificate** (target of task C-B3; (M) Lemma 9.11 (9.29) and Remark 9.12,
l. 3051-3148; (C) Prop. `induction`, l. 477-482; `induction.py`, `base`, l. 352-379):
`BaseReduced (cell k)` holds for all ten cells. -/
theorem baseReduced_cell (k : Fin 10) : BaseReduced (cell k) := by
  intro r hr0 hr1 idx
  have h := CB3.gapPos k idx r hr0 hr1
  rw [CB3.baseGap_real_eq] at h
  exact sub_pos.mp h

/-- **(S4) Base case** holds for all ten cells, by Lemma 9.11 (`baseCase_of_reduced`) and `baseReduced_cell`
((M) l. 3051-3078). -/
theorem baseCase_cell (k : Fin 10) : BaseCase.{u} (cell k) :=
  baseCase_of_reduced (cellSane_cell k) (baseReduced_cell k)

end QStab.Sec9


