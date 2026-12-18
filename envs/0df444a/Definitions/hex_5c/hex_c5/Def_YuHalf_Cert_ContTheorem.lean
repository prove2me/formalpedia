-- Prove2me | Definitions.hex_5c.hex_c5.Def_YuHalf_Cert_ContTheorem
-- name    : YuHalf_Cert_ContTheorem
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T22:17:24.114052+00:00
-- url     : https://prove2.me/theorems/5cc5e0bb-fc0a-5891-819b-689f74ba98cd
-- title:
--   Upstream Cont.Theorem: flow_ineq / flow_eq on [1/4, 27/50]
-- statement:
--   Upstream browse/QStab/Stage2/Cont/Theorem.lean, body unchanged. Assembles the Section 9 starting point, the continuation certificate (published upstream as QStab_Stage2_Cont_CertIface), the flow calculus and the central proposition into the (C) Theorem flow.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_c5.hex_fa.Def_QStab_Stage2_Cont_Flow
import Definitions.hex_2a.hex_bf.Def_QStab_Stage2_Cont_CertIface
import Definitions.hex_e4.hex_5f.Def_QStab_Stage2_Cont_Central
import Definitions.hex_f5.hex_32.Def_YuHalf_Cert_ContStart

/-!
# Section 10.6 and (C) Theorem `flow`: assembly of the extended continuation

Proves `(C)` Theorem `flow` (`refs/check/corrections_and_improvements.tex`, l. 566–592;
`(M)` Theorem 10.1 and Section 10.6, `refs/M/qstability_below_one_v6.txt`, l. 3218–3228, 3799–3820)
with **zero `sorry`s** in this file, assembling:
* `sec9_at_27_50` (`Start.lean`): inequality and strictness at `ρ_0 = 27/50` from Section 9;
* `crossing_lemma` and `eq_case_energy_le` (`Flow.lean`): `(M)` Lemma 10.7 and Section 10.6;
* `scalarHyp_of_mem` (`CertIface.lean`): `(C)` Lemma `continuationcert` on `[1/4, 27/50]`;
* `prop_10_10` (`Central.lean`): `(M)` Proposition 10.10.
-/

namespace QStab.Cont

open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Symmetry and dictator helpers -/

/-- Input-reversal symmetry `E D(T_ρ f) = E D(T_{|ρ|} f)` (`(M)` l. 3800; `(C)` l. 590). -/
theorem E_D_T_abs_cont (f : (ι → Bool) → ℝ) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = E (fun x => Spec.D (T |ρ| f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hT : ∀ x, T ρ f x = T (-ρ) f (fun i => !x i) := by
      intro x
      have := T_neg (-ρ) f x
      rwa [neg_neg] at this
    simp_rw [hT]
    exact E_comp_not (fun y => Spec.D (T (-ρ) f y))

/-- Dictators attain `E D(T_ρ f) = D(ρ)` (`(M)` l. 3454, 3808). -/
theorem dictator_eq_cont {f : (ι → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    E (fun x => Spec.D (T ρ f x)) = Spec.D ρ := by
  have key : ∀ x, Spec.D (T ρ f x) = Spec.D ρ := by
    intro x
    obtain ⟨i, hi | hi⟩ := hf
    · have hfe : f = fun y => sgn (y i) := funext hi
      rw [hfe, T_sgn]
      unfold sgn
      split_ifs <;> simp [D_neg]
    · have hfe : f = fun y => (-1) * sgn (y i) := funext fun y => by rw [hi]; ring
      rw [hfe, T_smul, T_sgn]
      unfold sgn
      split_ifs <;> simp [D_neg]
  simp_rw [key]
  exact E_const _

/-! ## Positive-correlation continuation (`ρ ∈ [1/4, 27/50]`) -/

/-- `(C)` Theorem `flow` inequality for `ρ ∈ [1/4, 27/50]` (`(M)` Section 10.6 Inequality, l. 3803–3807;
`(C)` l. 587–588): for balanced Boolean `f`, `D(ρ) ≤ E D(T_ρ f)`. -/
theorem flow_pos_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50)) :
    Spec.D ρ ≤ E (fun x => Spec.D (T ρ f x)) := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · exact (sec9_at_27_50 hB hbal).1
  · by_contra! hneg
    obtain ⟨r, hr_mem, hr_D, hr_E⟩ :=
      crossing_lemma hB hbal (by linarith [hρ.1]) hlt (by norm_num) (sec9_at_27_50 hB hbal).1 hneg
    have hr_cc : r ∈ Icc (1 / 4 : ℝ) (27 / 50) := ⟨by linarith [hρ.1, hr_mem.1], hr_mem.2⟩
    have hr_oo : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr_cc.1], by linarith [hr_cc.2]⟩
    have hd : IsDictator f := prop_10_10 hB hbal hr_oo (scalarHyp_of_mem hr_cc) hr_D hr_E
    have heq := dictator_eq_cont hd ρ
    linarith

/-- `(C)` Theorem `flow` equality case for `ρ ∈ [1/4, 27/50]` (`(M)` Section 10.6 Equality, l. 3808–3818;
`(C)` l. 589–590): if `E D(T_ρ f) = D(ρ)` for balanced Boolean `f`, then `f` is a dictator. -/
theorem flow_pos_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 4 : ℝ) (27 / 50))
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D ρ) :
    IsDictator f := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · exact (sec9_at_27_50 hB hbal).2 heq
  · have hE : energy (T ρ f) ≤ K ρ :=
      eq_case_energy_le hB hbal (by norm_num) (by norm_num) ⟨hρ.1, hlt⟩
        (fun r hr => flow_pos_ineq hB hbal hr) heq
    have hρ_oo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    exact prop_10_10 hB hbal hρ_oo (scalarHyp_of_mem hρ) heq hE

/-! ## Two-sided extended continuation (`1/4 ≤ |ρ| ≤ 27/50`, `(C)` Theorem `flow`, l. 566–592) -/

/-- `(C)` Theorem `flow` (inequality, l. 566–570): for balanced Boolean `f` and `1/4 ≤ |ρ| ≤ 27/50`,
`D(|ρ|) ≤ E D(T_ρ f)`. -/
theorem flow_ineq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ1 : 1 / 4 ≤ |ρ|) (hρ2 : |ρ| ≤ 27 / 50) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  rw [E_D_T_abs_cont]
  exact flow_pos_ineq hB hbal ⟨hρ1, hρ2⟩

/-- `(C)` Theorem `flow` (equality only for dictators, l. 566–571): for balanced Boolean `f` and
`1/4 ≤ |ρ| ≤ 27/50`, `E D(T_ρ f) = D(|ρ|)` implies `IsDictator f`. -/
theorem flow_eq {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ1 : 1 / 4 ≤ |ρ|) (hρ2 : |ρ| ≤ 27 / 50)
    (heq : E (fun x => Spec.D (T ρ f x)) = Spec.D |ρ|) :
    IsDictator f := by
  rw [E_D_T_abs_cont] at heq
  exact flow_pos_eq hB hbal ⟨hρ1, hρ2⟩ heq

/-- `(C)` Theorem `flow` (combined statement with `D(ρ)` and `iff`, l. 566–571):
for balanced Boolean `f` and `1/4 ≤ |ρ| ≤ 27/50`, `D(ρ) ≤ E D(T_ρ f)` and
`E D(T_ρ f) = D(ρ) ↔ IsDictator f`. -/
theorem flow_main {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hbal : E f = 0)
    {ρ : ℝ} (hρ1 : 1 / 4 ≤ |ρ|) (hρ2 : |ρ| ≤ 27 / 50) :
    Spec.D ρ ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (E (fun x => Spec.D (T ρ f x)) = Spec.D ρ ↔ IsDictator f) := by
  refine ⟨?_, ⟨fun heq => ?_, fun hd => dictator_eq_cont hd ρ⟩⟩
  · rw [← D_abs]
    exact flow_ineq hB hbal hρ1 hρ2
  · rw [← D_abs] at heq
    exact flow_eq hB hbal hρ1 hρ2 heq

end QStab.Cont


