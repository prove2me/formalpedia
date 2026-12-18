-- Prove2me | Definitions.hex_3e.hex_17.Def_YuHalf_Cert_Stage2Assembly
-- name    : YuHalf_Cert_Stage2Assembly
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:19:42.090897+00:00
-- url     : https://prove2.me/theorems/3e17609d-30fc-590b-a8e9-a87f57e512ac
-- title:
--   Upstream Stage2.Assembly: QStab.halfOrderOld_both, the R_old band
-- statement:
--   Upstream browse/QStab/Stage2/Assembly.lean, body unchanged. Combines the three regimes (|rho| <= 1/4, 1/4 <= |rho| <= 27/50, 13/25 <= |rho| <= R_old) into the Boolean inequality and equality case on [0, R_old]. This is the single missing piece for the YuHalf full-range headlines H2a-H2d and hence for the YuQ9_E805b -> YuQ9_E810 chain.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_cf.hex_06.Def_QStab_Stage1_Assembly
import Definitions.hex_5c.hex_c5.Def_YuHalf_Cert_ContTheorem
import Definitions.hex_d1.hex_d2.Def_YuHalf_Cert_Theorem91

/-!
# Stage 2 assembly: **S2** (`HalfOrderOld`) and **S2e** (`HalfOrderOldEquality`)

Combines:
* Stage 1 (`|ρ| ≤ 1/4`, `QStab.Stage1.Assembly`): `boolean_quarter_ineq`, `boolean_quarter_eq`;
* Section 10 extended continuation (`1/4 ≤ |ρ| ≤ 27/50`, `QStab.Stage2.Cont.Theorem`): `Cont.flow_ineq`, `Cont.flow_eq`;
* Section 9 dimension induction (`13/25 ≤ |ρ| ≤ R_old`, `QStab.Stage2.Theorem91`): `Sec9.boolean_section9_ineq`, `Sec9.boolean_section9_eq`;
* `spec_of_boolean` (`QStab.Stage1.Assembly`) to lift from balanced Boolean functions to balanced bounded functions `[-1, 1]` on `Fin N → Bool`.

Paper reference: `(C)` Proof of Theorem `half` (`refs/check/corrections_and_improvements.tex`, lines 595–611).
-/

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `0 ≤ R_old ≤ 1`. -/
theorem R_old_bounds : 0 ≤ Spec.R_old ∧ Spec.R_old ≤ 1 := by
  refine ⟨by unfold Spec.R_old; positivity, ?_⟩
  unfold Spec.R_old
  rw [Real.sqrt_le_one]
  norm_num

/-- `(C)` Theorem `half`, Boolean inequality on `[0, R_old]` (lines 595–611). -/
theorem boolean_old_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : |ρ| ≤ Spec.R_old) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rcases le_or_gt |ρ| (1 / 4) with h1 | h1
  · exact boolean_quarter_ineq hB hbal h1
  · rcases le_or_gt |ρ| (27 / 50) with h2 | h2
    · exact Cont.flow_ineq hB hbal h1.le h2
    · exact Sec9.boolean_section9_ineq hB hbal (by linarith) hρ

/-- `(C)` Theorem `half`, Boolean equality case on `(0, R_old]` (lines 595–611). -/
theorem boolean_old_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ : |ρ| ≤ Spec.R_old)
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ|) :
    IsDictator f := by
  rcases le_or_gt |ρ| (1 / 4) with h1 | h1
  · exact boolean_quarter_eq hB hbal hρ0 h1 heq
  · rcases le_or_gt |ρ| (27 / 50) with h2 | h2
    · exact Cont.flow_eq hB hbal h1.le h2 heq
    · exact Sec9.boolean_section9_eq hB hbal (by linarith) hρ heq

/-- **S2** and **S2e** together (`(C)` Theorem `half`). -/
theorem halfOrderOld_both :
    Spec.DictatorInequality Spec.R_old ∧ Spec.EqualityOnlyDictators Spec.R_old :=
  spec_of_boolean R_old_bounds.2
    (fun _ _ _ hB hbal hρ => boolean_old_ineq hB hbal hρ)
    (fun _ _ _ hB hbal hρ0 hρ heq => boolean_old_eq hB hbal hρ0 hρ heq)

end QStab


