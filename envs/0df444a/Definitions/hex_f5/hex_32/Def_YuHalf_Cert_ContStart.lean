-- Prove2me | Definitions.hex_f5.hex_32.Def_YuHalf_Cert_ContStart
-- name    : YuHalf_Cert_ContStart
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:14:56.859071+00:00
-- url     : https://prove2.me/theorems/f532f262-a320-5d1d-810b-09574bff3b0f
-- title:
--   Upstream Cont.Start: the 27/50 starting contract for the Section 10 continuation
-- statement:
--   Upstream browse/QStab/Stage2/Cont/Start.lean, body unchanged: the single input from Section 9 required by the continuation argument, at correlation rho_0 = 27/50.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_d1.hex_d2.Def_YuHalf_Cert_Theorem91

/-!
# Section 10 continuation: starting contract from Section 9 at `ρ_0 = 27/50`

Contract for the single input from `(M)` Section 9 (`Theorem 9.1` / `(C)` Proposition `induction`,
`refs/M/qstability_below_one_v6.txt` l. 3224–3228, `refs/check/corrections_and_improvements.tex`
l. 440–442, 587) required by the Section 10 continuation argument: at correlation `ρ_0 = 27/50 ∈ [13/25, R_{\rm old}]`,
every balanced Boolean function `f` satisfies `E D(T_{27/50} f) ≥ D(27/50)`, with equality only
for dictators.
-/

namespace QStab.Cont

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(M)` Theorem 9.1 / `(C)` Proposition `induction` specialized to `ρ_0 = 27/50`
(`(M)` (10.1), l. 3225–3228; `(C)` l. 587): for balanced Boolean `f`,
`E D(T_{27/50} f) ≥ D(27/50)`, with equality only for dictators. -/
theorem sec9_at_27_50 {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0) :
    Spec.D (27 / 50) ≤ E (fun x => Spec.D (T (27 / 50) f x)) ∧
      (E (fun x => Spec.D (T (27 / 50) f x)) = Spec.D (27 / 50) → IsDictator f) :=
  ⟨Sec9.boolean_at_27_50_ineq hB hbal, (Sec9.boolean_at_27_50_eq hB hbal).mp⟩

end QStab.Cont


