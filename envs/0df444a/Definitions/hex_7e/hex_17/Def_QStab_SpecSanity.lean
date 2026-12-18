-- Prove2me | Definitions.hex_7e.hex_17.Def_QStab_SpecSanity
-- name    : QStab_SpecSanity
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T12:09:56.926473+00:00
-- url     : https://prove2.me/theorems/7e17c95d-ff24-5735-985b-026c093d404b
-- title:
--   Upstream lift: QStab.SpecSanity
-- statement:
--   Verbatim lift of the upstream file QStab.SpecSanity from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: `D(t) > 1` for `|t| < 1`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_10.hex_cc.Def_Def_QStab_Cert_ClosureDefs
import Definitions.hex_82.hex_26.Def_QStab_Cert_Pair_JetSound
import Definitions.hex_cf.hex_06.Def_QStab_Stage1_Assembly
import Definitions.hex_26.hex_ff.Def_QStab_Stage2_Cont_Cert_Checker
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# QStab: sanity checks for the specification

These theorems are not used by the headlines. They document that the statements in `QStab/Spec.lean` are
neither vacuous nor weaker than intended:

* `deficit_dictator`: dictators have deficit `0` (the inequality is sharp; the equality statements are not vacuous).
* `deficit_const_one_neg`: without the balance hypothesis the inequality fails (the constant `1`).
* `deficit_unbounded_neg`: without the boundedness hypothesis the inequality fails (`2 x_0` at `ρ = 1/2`).
* `deficit_unbounded_neg_quarter`: the same inside the Stage 1 range (`4 x_0` at `ρ = 1/4`).
* `deficit_zero_rho`: at `ρ = 0` every balanced function has deficit `0`, so `0 < |ρ|` is needed for uniqueness.
* `deficit_parity_pos`: a non-dictator (the parity `x_0 x_1`) with strictly positive deficit for `0 < |ρ| < 1`.
* `g_form`: the papers' form `E[√(T_ρ g) + √(1 - T_ρ g)]` with `g = (1 + f)/2` equals `E D(T_ρ f)`.
-/

namespace QStab.SpecSanity

open QStab

/-- `D(t) > 1` for `|t| < 1`. -/
theorem D_gt_one {t : ℝ} (h : |t| < 1) : 1 < Spec.D t := by
  unfold Spec.D
  have h1 : 0 < 1 - t ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one t).mpr h
    linarith
  have h2 : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1
  rw [Real.lt_sqrt (by norm_num)]
  linarith

/-- `D` is strictly decreasing on `[0, 1]`. -/
theorem D_strictAntiOn : StrictAntiOn Spec.D (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold Spec.D
  apply Real.sqrt_lt_sqrt (by positivity)
  have h0 : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hlt : 1 - b ^ 2 < 1 - a ^ 2 := by nlinarith [ha.1, hb.1]
  linarith [Real.sqrt_lt_sqrt h0 hlt]

/-- Dictators have deficit zero for `|ρ| ≤ 1`. -/
theorem deficit_dictator {N : ℕ} (i : Fin N) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Spec.deficit ρ (fun x : Fin N → Bool => if x i then 1 else -1) = 0 := by
  have hd : IsDictator (fun x : Fin N → Bool => if x i then (1 : ℝ) else -1) :=
    ⟨i, Or.inl fun _ => rfl⟩
  rw [Spec.deficit, spec_expect_eq]
  simp_rw [spec_noiseOp_eq]
  rw [dictator_eq hd hρ, sub_self]

/-- The balance hypothesis cannot be dropped: the constant `1` is bounded, and its deficit is negative for
`|ρ| < 1`. -/
theorem deficit_const_one_neg (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Spec.deficit ρ (fun _ : Fin N → Bool => (1 : ℝ)) < 0 := by
  rw [Spec.deficit, spec_expect_eq]
  simp_rw [spec_noiseOp_eq, T_const, E_const]
  have h1 : Spec.D 1 = 1 := by norm_num [Spec.D]
  have h2 := D_gt_one (t := |ρ|) (by rwa [abs_abs])
  linarith

/-- The boundedness hypothesis cannot be dropped: `f = 2 x_0` on `{-1,1}^1` is balanced, and at `ρ = 1/2` its
deficit is negative. -/
theorem deficit_unbounded_neg :
    Spec.IsBalanced (fun x : Fin 1 → Bool => if x 0 then (2 : ℝ) else -2) ∧
      Spec.deficit (1 / 2) (fun x : Fin 1 → Bool => if x 0 then (2 : ℝ) else -2) < 0 := by
  have hf : (fun x : Fin 1 → Bool => if x 0 then (2 : ℝ) else -2) = fun x => 2 * sgn (x 0) := by
    funext x
    unfold sgn
    split_ifs <;> norm_num
  constructor
  · rw [spec_isBalanced_iff, hf, E_smul, E_sgn, mul_zero]
  · rw [Spec.deficit, spec_expect_eq]
    simp_rw [spec_noiseOp_eq]
    rw [hf]
    simp_rw [T_smul, T_sgn]
    have h1 : ∀ x : Fin 1 → Bool, Spec.D (2 * (1 / 2 * sgn (x 0))) = 1 := by
      intro x
      unfold sgn
      split_ifs <;> norm_num [Spec.D]
    simp_rw [h1, E_const]
    have h2 := D_gt_one (t := |(1 : ℝ) / 2|) (by rw [abs_abs, abs_of_pos (by norm_num)]; norm_num)
    linarith

/-- The boundedness hypothesis cannot be dropped even in the Stage 1 range `|ρ| ≤ 1/4`: `f = 4 x_0` on
`{-1,1}^1` is balanced, and at `ρ = 1/4` its deficit is negative (`T_{1/4} f = x_0`). -/
theorem deficit_unbounded_neg_quarter :
    Spec.IsBalanced (fun x : Fin 1 → Bool => if x 0 then (4 : ℝ) else -4) ∧
      Spec.deficit (1 / 4) (fun x : Fin 1 → Bool => if x 0 then (4 : ℝ) else -4) < 0 := by
  have hf : (fun x : Fin 1 → Bool => if x 0 then (4 : ℝ) else -4) = fun x => 4 * sgn (x 0) := by
    funext x
    unfold sgn
    split_ifs <;> norm_num
  constructor
  · rw [spec_isBalanced_iff, hf, E_smul, E_sgn, mul_zero]
  · rw [Spec.deficit, spec_expect_eq]
    simp_rw [spec_noiseOp_eq]
    rw [hf]
    simp_rw [T_smul, T_sgn]
    have h1 : ∀ x : Fin 1 → Bool, Spec.D (4 * (1 / 4 * sgn (x 0))) = 1 := by
      intro x
      unfold sgn
      split_ifs <;> norm_num [Spec.D]
    simp_rw [h1, E_const]
    have h2 := D_gt_one (t := |(1 : ℝ) / 4|) (by rw [abs_abs, abs_of_pos (by norm_num)]; norm_num)
    linarith

/-- At `ρ = 0` every balanced function has deficit zero (so the equality statements need `0 < |ρ|`). -/
theorem deficit_zero_rho {N : ℕ} (f : (Fin N → Bool) → ℝ) (hf : Spec.IsBalanced f) :
    Spec.deficit 0 f = 0 := by
  rw [spec_isBalanced_iff] at hf
  rw [Spec.deficit, spec_expect_eq]
  simp_rw [spec_noiseOp_eq, T_zero_A, hf, E_const, abs_zero, sub_self]

/-- A balanced bounded non-dictator with strictly positive deficit: the parity `x_0 x_1` on `{-1,1}^2`, for
`0 < |ρ| < 1`. -/
theorem deficit_parity_pos {ρ : ℝ} (h0 : 0 < |ρ|) (h1 : |ρ| < 1) :
    Spec.IsBalanced (fun x : Fin 2 → Bool => (if x 0 then (1 : ℝ) else -1) * (if x 1 then 1 else -1)) ∧
      Spec.IsBounded (fun x : Fin 2 → Bool => (if x 0 then (1 : ℝ) else -1) * (if x 1 then 1 else -1)) ∧
      ¬ Spec.IsDictator (fun x : Fin 2 → Bool => (if x 0 then (1 : ℝ) else -1) * (if x 1 then 1 else -1)) ∧
      0 < Spec.deficit ρ (fun x : Fin 2 → Bool => (if x 0 then (1 : ℝ) else -1) * (if x 1 then 1 else -1)) := by
  have hchi : (fun x : Fin 2 → Bool => (if x 0 then (1 : ℝ) else -1) * (if x 1 then 1 else -1)) =
      chi ({0, 1} : Finset (Fin 2)) := by
    funext x
    rw [chi, Finset.prod_pair (by decide)]
    rfl
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [spec_isBalanced_iff, hchi, ← fc_empty, fc_chi]
    simp
  · intro x
    dsimp only
    split_ifs <;> norm_num
  · rintro ⟨i, h | h⟩ <;> fin_cases i
    · have := h ![true, false]
      norm_num at this
    · have := h ![false, true]
      norm_num at this
    · have := h ![true, true]
      norm_num at this
    · have := h ![true, true]
      norm_num at this
  · rw [Spec.deficit, spec_expect_eq]
    simp_rw [spec_noiseOp_eq]
    rw [hchi]
    simp_rw [T_chi, hcard]
    have hval : ∀ x : Fin 2 → Bool, Spec.D (ρ ^ 2 * chi ({0, 1} : Finset (Fin 2)) x) = Spec.D (|ρ| ^ 2) := by
      intro x
      rw [chi, Finset.prod_pair (by decide), sq_abs]
      unfold sgn
      split_ifs <;> simp [D_neg]
    simp_rw [hval, E_const]
    have hsq : |ρ| ^ 2 < |ρ| := by nlinarith
    have := D_strictAntiOn ⟨by positivity, by nlinarith⟩ ⟨abs_nonneg ρ, h1.le⟩ hsq
    linarith

/-- The papers' form: for bounded `f`, `|ρ| ≤ 1` and `g = (1 + f)/2`,
`E D(T_ρ f) = E[√(T_ρ g) + √(1 - T_ρ g)]`. -/
theorem g_form {N : ℕ} (f : (Fin N → Bool) → ℝ) (hf : Spec.IsBounded f) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Spec.expect (fun x => Spec.D (Spec.noiseOp ρ f x)) =
      Spec.expect (fun x => Real.sqrt (Spec.noiseOp ρ (fun y => (1 + f y) / 2) x) +
        Real.sqrt (1 - Spec.noiseOp ρ (fun y => (1 + f y) / 2) x)) := by
  congr 1
  funext x
  simp only [spec_noiseOp_eq]
  have hT : T ρ (fun y => (1 + f y) / 2) x = (1 + T ρ f x) / 2 := by
    have h1 : (fun y => (1 + f y) / 2) = fun y => (fun _ => (1 : ℝ) / 2) y + (fun y => 1 / 2 * f y) y := by
      funext y
      ring
    rw [h1, T_add, T_const, T_smul]
    ring
  rw [hT, D_eq_add_sqrt (abs_T_le_one hρ hf x), show 1 - (1 + T ρ f x) / 2 = (1 - T ρ f x) / 2 by ring]

end QStab.SpecSanity


