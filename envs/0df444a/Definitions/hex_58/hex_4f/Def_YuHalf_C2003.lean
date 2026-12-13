-- Prove2me | Definitions.hex_58.hex_4f.Def_YuHalf_C2003
-- name    : YuHalf_C2003
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T03:11:50.527069+00:00
-- url     : https://prove2.me/theorems/584fc65d-75a5-576c-b55d-c3fe16a68953

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.SplitIfs

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.BigOperators.Field

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

import Mathlib.Algebra.Group.Action.Equidecomp

import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

import Mathlib.Data.Fin.Init

import Mathlib.Data.Finset.BooleanAlgebra

import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Insert

import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Fintype.Powerset

import Mathlib.Logic.Basic

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Mathlib.Probability.Kernel.Basic

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

import Mathlib.Algebra.DirectSum.Basic

import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Interval.Set.Defs

import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Fourier analysis on the cube and the noise operator (blueprint F1, F2)

Contracts (owned by the worker assigned to this file; statements frozen by the lead):
the bridge to the Spec, basic properties of `T`, the Walsh expansion, Parseval, the action of `T` on characters,
injectivity of `T_ρ` for `ρ ≠ 0`, reflections, and dictators.

Paper references: (M) Sec. 1.1 and Sec. 3 (standard facts), (M) Sec. 7.2 (reflections).

## Proof plan

* `kfac ρ a b = (1 + ρ sgn a sgn b)/2`, hence (`Finset.prod_one_add`)
  `∏_i kfac ρ (x i) (y i) = 2^{-n} Σ_S ρ^{|S|} χ_S(x) χ_S(y)` (`kernel_expand`), and therefore
  `T_ρ f = Σ_S ρ^{|S|} f̂(S) χ_S` (`T_eq_sum_fc`).
* At `ρ = 1` the kernel is the indicator of `x = y` (`kernel_one`), so `T_1 f = f`, which gives the Walsh
  expansion.
* Orthonormality: `χ_S χ_U = ∏_i (…)` is a product of coordinate functions, so its sum over the cube is the
  product of the coordinate sums (`Fintype.prod_sum`), each of which is `2` or `0`.
* Everything else (Plancherel, `T χ_S = ρ^{|S|} χ_S`, `(T f)^ = ρ^{|S|} f̂`, injectivity) follows by linearity.
* Reflections are involutive bijections of the cube; the kernel is invariant under simultaneous reflection.
-/

namespace QStab

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Bridge to the Spec -/

/-- The Spec's noise operator is `T` on `ι = Fin N`. -/
theorem spec_noiseOp_eq {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    Spec.noiseOp ρ f x = T ρ f x := by
  rfl

/-- The Spec's average is `E` on `ι = Fin N`. -/
theorem spec_expect_eq {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.expect f = E f := by
  rw [Spec.expect, E, Fintype.card_fin]

/-- Spec balancedness is `E f = 0`. -/
theorem spec_isBalanced_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.IsBalanced f ↔ E f = 0 := by
  rw [Spec.IsBalanced, E, div_eq_zero_iff]
  constructor
  · exact fun h => Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (pow_ne_zero _ two_ne_zero)

/-- Spec dictators are internal dictators. -/
theorem spec_isDictator_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.IsDictator f ↔ IsDictator f := by
  have h : ∀ b : Bool, (if b then (-1 : ℝ) else 1) = -sgn b := by
    intro b; cases b <;> simp [sgn]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr fun x => by rw [hi x, h]⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr fun x => by rw [hi x, h]⟩

/-! ## Basic properties of `E` and `T` -/

theorem E_add (f g : (ι → Bool) → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp only [E, Finset.sum_add_distrib, add_div]

theorem E_smul (c : ℝ) (f : (ι → Bool) → ℝ) : E (fun x => c * f x) = c * E f := by
  simp only [E, ← Finset.mul_sum, mul_div_assoc]

/-- The cube has `2 ^ |ι|` points. -/
theorem card_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool]

theorem E_const (c : ℝ) : E (fun _ : ι → Bool => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
  push_cast
  exact mul_div_cancel_left₀ c (pow_ne_zero _ two_ne_zero)

theorem E_mono {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Strict monotonicity of `E`. -/
theorem E_lt_of_le_of_lt {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) (x₀ : ι → Bool) (h₀ : f x₀ < g x₀) :
    E f < E g :=
  div_lt_div_of_pos_right (Finset.sum_lt_sum (fun x _ => h x) ⟨x₀, Finset.mem_univ _, h₀⟩)
    (by positivity)

/-- `E` of a finite sum of functions. -/
theorem E_sum {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    E (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, E (F a) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem T_add (ρ : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f y + g y) x = T ρ f x + T ρ g x := by
  simp only [T, mul_add, Finset.sum_add_distrib]

theorem T_smul (ρ c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => c * f y) x = c * T ρ f x := by
  simp only [T, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- One coordinate of the kernel sums to one. -/
theorem sum_kfac (ρ : ℝ) (a : Bool) : ∑ b : Bool, kfac ρ a b = 1 := by
  cases a <;> simp [kfac] <;> ring

theorem kfac_comm (ρ : ℝ) (a b : Bool) : kfac ρ a b = kfac ρ b a := by
  cases a <;> cases b <;> rfl

/-- The noise kernel has unit mass: for every real `ρ`, the weights sum to one. (When `|ρ| ≤ 1` the weights are also
nonnegative, so that the kernel is a probability kernel; nonnegativity is not asserted here.) -/
theorem kernel_sum_one (ρ : ℝ) (x : ι → Bool) : ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => kfac ρ (x i) b)
  simp only [sum_kfac, Finset.prod_const_one] at h
  exact h.symm

/-- `T_ρ` fixes constants. -/
theorem T_const (ρ c : ℝ) (x : ι → Bool) : T ρ (fun _ => c) x = c := by
  simp only [T, ← Finset.sum_mul, kernel_sum_one, one_mul]

/-- `T_ρ` preserves expectations. -/
theorem E_T (ρ : ℝ) (f : (ι → Bool) → ℝ) : E (T ρ f) = E f := by
  unfold E T
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ x : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := by
    rw [← kernel_sum_one ρ y]
    exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => kfac_comm ρ _ _
  rw [this, one_mul]

/-- For `|ρ| ≤ 1`, `T_ρ` maps `[-1,1]`-valued functions to `[-1,1]`-valued functions. -/
theorem abs_T_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBounded f) (x : ι → Bool) :
    |T ρ f x| ≤ 1 := by
  have hk : ∀ a b, 0 ≤ kfac ρ a b := by
    intro a b
    have := abs_le.mp hρ
    unfold kfac
    split_ifs <;> linarith
  have hK : ∀ y : ι → Bool, 0 ≤ ∏ i, kfac ρ (x i) (y i) :=
    fun y => Finset.prod_nonneg fun i _ => hk _ _
  calc |T ρ f x| = |∑ y, (∏ i, kfac ρ (x i) (y i)) * f y| := rfl
    _ ≤ ∑ y, |(∏ i, kfac ρ (x i) (y i)) * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hK y)]
        exact mul_le_of_le_one_right (hK y) (hf y)
    _ = 1 := kernel_sum_one ρ x

theorem kfac_neg (ρ : ℝ) (a b : Bool) : kfac (-ρ) a b = kfac ρ (!a) b := by
  cases a <;> cases b <;> simp [kfac] <;> ring

/-- `T_{-ρ} f (x) = T_ρ f (-x)`. -/
theorem T_neg (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T (-ρ) f x = T ρ f (fun i => !x i) := by
  simp only [T, kfac_neg]

omit [Fintype ι] [DecidableEq ι] in
theorem reflectMask_reflectMask (m x : ι → Bool) : reflectMask m (reflectMask m x) = x := by
  funext i
  simp only [reflectMask, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Reflections in a mask permute the cube. -/
theorem sum_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    ∑ x, g (reflectMask m x) = ∑ x, g x :=
  Fintype.sum_bijective (reflectMask m) (Function.Involutive.bijective (reflectMask_reflectMask m))
    _ _ (fun _ => rfl)

/-- Reflections in a mask preserve the uniform measure. -/
theorem E_comp_reflectMask (m : ι → Bool) (g : (ι → Bool) → ℝ) :
    E (fun x => g (reflectMask m x)) = E g := by
  unfold E
  rw [sum_comp_reflectMask]

/-- The map `x ↦ -x` preserves the uniform measure. -/
theorem E_comp_not (g : (ι → Bool) → ℝ) : E (fun x => g (fun i => !x i)) = E g := by
  rw [← E_comp_reflectMask (fun _ => true) g]
  congr 1
  funext x
  congr 1
  funext i
  simp [reflectMask]

theorem kfac_xor (ρ : ℝ) (a b c : Bool) : kfac ρ (xor a c) (xor b c) = kfac ρ a b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Reflections commute with `T`. -/
theorem T_comp_reflectMask (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => f (reflectMask m y)) x = T ρ f (reflectMask m x) := by
  unfold T
  refine Eq.trans ?_ (sum_comp_reflectMask m _)
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  congr 1
  exact Finset.prod_congr rfl fun i _ => (kfac_xor ρ (x i) (y i) (m i)).symm

/-! ## Walsh expansion -/

omit [Fintype ι] [DecidableEq ι] in
theorem chi_empty (x : ι → Bool) : chi ∅ x = 1 := by
  simp [chi]

omit [Fintype ι] [DecidableEq ι] in
theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

theorem sgn_eq_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

/-- `χ_S` as a product over all coordinates. -/
theorem chi_eq_prod_univ (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ i, (if i ∈ S then sgn (x i) else 1) := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, chi]

/-- `Σ_x χ_S(x) χ_U(x) = 2^n [S = U]`. -/
theorem sum_chi_mul_chi (S U : Finset ι) :
    ∑ x : ι → Bool, chi S x * chi U x = if S = U then 2 ^ Fintype.card ι else 0 := by
  have h : ∀ x : ι → Bool, chi S x * chi U x =
      ∏ i, ((if i ∈ S then sgn (x i) else 1) * (if i ∈ U then sgn (x i) else 1)) := by
    intro x
    rw [chi_eq_prod_univ, chi_eq_prod_univ, Finset.prod_mul_distrib]
  have h2 := Fintype.prod_sum
    (fun (i : ι) (b : Bool) => (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1))
  simp only [h]
  rw [← h2]
  have hcoord : ∀ i, ∑ b : Bool, (if i ∈ S then sgn b else 1) * (if i ∈ U then sgn b else 1) =
      if (i ∈ S ↔ i ∈ U) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> norm_num [hS, hU, Fintype.sum_bool, sgn]
  simp only [hcoord]
  split_ifs with hSU
  · subst hSU
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ U) :=
      not_forall.mp fun h => hSU (Finset.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Orthonormality: `E[χ_S χ_T] = [S = T]`. -/
theorem E_chi_mul_chi (S U : Finset ι) :
    E (fun x => chi S x * chi U x) = if S = U then 1 else 0 := by
  unfold E
  rw [sum_chi_mul_chi]
  split_ifs
  · exact div_self (pow_ne_zero _ two_ne_zero)
  · exact zero_div _

/-- `f̂` of a character. -/
theorem fc_chi (S U : Finset ι) : fc (chi S) U = if S = U then 1 else 0 :=
  E_chi_mul_chi S U

theorem kfac_eq (ρ : ℝ) (a b : Bool) : kfac ρ a b = (1 + ρ * (sgn a * sgn b)) / 2 := by
  cases a <;> cases b <;> norm_num [kfac, sgn] <;> ring

omit [DecidableEq ι] in
/-- Walsh expansion of the noise kernel:
`∏_i kfac ρ (x i) (y i) = 2^{-n} Σ_S ρ^{|S|} χ_S(x) χ_S(y)`. -/
theorem kernel_expand (ρ : ℝ) (x y : ι → Bool) :
    ∏ i, kfac ρ (x i) (y i) =
      (∑ S : Finset ι, ρ ^ S.card * chi S x * chi S y) / 2 ^ Fintype.card ι := by
  simp only [kfac_eq]
  rw [Finset.prod_div_distrib, Finset.prod_one_add, Finset.powerset_univ]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [chi, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  · rw [Finset.prod_const, Finset.card_univ]

/-- Fourier formula for the noise operator: `T_ρ f = Σ_S ρ^{|S|} f̂(S) χ_S`. -/
theorem T_eq_sum_fc (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ f x = ∑ S : Finset ι, ρ ^ S.card * fc f S * chi S x := by
  simp only [T, kernel_expand, fc, E, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [DecidableEq ι] in
/-- At `ρ = 1` the kernel is the indicator of the diagonal. -/
theorem kernel_one (x y : ι → Bool) : ∏ i, kfac 1 (x i) (y i) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    norm_num [kfac]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kfac, hi])

/-- `T_1` is the identity. -/
theorem T_one (f : (ι → Bool) → ℝ) (x : ι → Bool) : T 1 f x = f x := by
  simp [T, kernel_one]

/-- The Walsh expansion `f = Σ_S f̂(S) χ_S`. -/
theorem fourier_expansion (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, fc f S * chi S x := by
  calc f x = T 1 f x := (T_one f x).symm
    _ = ∑ S : Finset ι, 1 ^ S.card * fc f S * chi S x := T_eq_sum_fc 1 f x
    _ = ∑ S : Finset ι, fc f S * chi S x := by simp

/-- Plancherel: `E[f g] = Σ_S f̂(S) ĝ(S)`. -/
theorem plancherel (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * g x) = ∑ S : Finset ι, fc f S * fc g S := by
  have h : (fun x => f x * g x) = fun x => ∑ S : Finset ι, fc f S * (g x * chi S x) := by
    funext x
    conv_lhs => rw [fourier_expansion f x]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [E_smul]
  rfl

/-- `T_ρ χ_S = ρ^{|S|} χ_S`. -/
theorem T_chi (ρ : ℝ) (S : Finset ι) (x : ι → Bool) : T ρ (chi S) x = ρ ^ S.card * chi S x := by
  rw [T_eq_sum_fc]
  simp [fc_chi]

/-- `(T_ρ f)^(S) = ρ^{|S|} f̂(S)`. -/
theorem fc_T (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : fc (T ρ f) S = ρ ^ S.card * fc f S := by
  have h : (fun x => T ρ f x * chi S x) =
      fun x => ∑ U : Finset ι, ρ ^ U.card * fc f U * (chi U x * chi S x) := by
    funext x
    rw [T_eq_sum_fc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun U _ => by ring
  show E (fun x => T ρ f x * chi S x) = _
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi]
  simp

/-- `f̂(∅) = E f`. -/
theorem fc_empty (f : (ι → Bool) → ℝ) : fc f ∅ = E f := by
  simp [fc, chi]

/-- For Boolean `f`, `Σ_S f̂(S)² = 1`. -/
theorem sum_fc_sq_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    ∑ S : Finset ι, fc f S ^ 2 = 1 := by
  have h1 : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
    funext x
    rcases hf x with h | h <;> rw [h] <;> norm_num
  have := plancherel f f
  rw [h1, E_const] at this
  simp only [sq]
  exact this.symm

/-- For bounded `f`, `Σ_S f̂(S)² ≤ 1`. -/
theorem sum_fc_sq_le_one_of_isBounded {f : (ι → Bool) → ℝ} (hf : IsBounded f) :
    ∑ S : Finset ι, fc f S ^ 2 ≤ 1 := by
  have h1 : ∀ x, f x * f x ≤ 1 := by
    intro x
    have h := hf x
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (f x)]
  have h2 := plancherel f f
  simp only [sq, ← h2]
  calc E (fun x => f x * f x) ≤ E (fun _ => (1 : ℝ)) := E_mono h1
    _ = 1 := E_const 1

/-- `T_ρ` is injective for `ρ ≠ 0`. -/
theorem T_injective {ρ : ℝ} (hρ : ρ ≠ 0) {f g : (ι → Bool) → ℝ} (h : ∀ x, T ρ f x = T ρ g x) :
    f = g := by
  have hfg : ∀ S, fc f S = fc g S := by
    intro S
    have h1 : fc (T ρ f) S = fc (T ρ g) S := by
      have : T ρ f = T ρ g := funext h
      rw [this]
    rw [fc_T, fc_T] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ hρ) h1
  funext x
  rw [fourier_expansion f x, fourier_expansion g x]
  exact Finset.sum_congr rfl fun S _ => by rw [hfg S]

/-! ## Dictators -/

/-- `T_ρ x_i = ρ x_i`. -/
theorem T_sgn (ρ : ℝ) (i : ι) (x : ι → Bool) : T ρ (fun y => sgn (y i)) x = ρ * sgn (x i) := by
  have h : (fun y : ι → Bool => sgn (y i)) = chi {i} := by
    funext y
    rw [chi_singleton]
  rw [h, T_chi, chi_singleton, Finset.card_singleton, pow_one]

/-- `E x_i = 0`. -/
theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have h := E_chi_mul_chi ({i} : Finset ι) ∅
  simp only [chi_singleton, chi_empty, mul_one] at h
  rw [h, if_neg (Finset.singleton_ne_empty i)]

/-- Dictators are Boolean and balanced. -/
theorem IsDictator.isBoolean_and_balanced {f : (ι → Bool) → ℝ} (hf : IsDictator f) :
    IsBoolean f ∧ E f = 0 := by
  obtain ⟨i, hi | hi⟩ := hf
  · have hfe : f = fun x => sgn (x i) := funext hi
    subst hfe
    exact ⟨fun x => sgn_eq_or (x i), E_sgn i⟩
  · have hfe : f = fun x => -sgn (x i) := funext hi
    subst hfe
    refine ⟨fun x => ?_, ?_⟩
    · rcases sgn_eq_or (x i) with h | h <;> simp [h]
    · have h1 : E (fun x : ι → Bool => -sgn (x i)) = E (fun x => (-1) * sgn (x i)) := by
        congr 1
        funext x
        ring
      rw [h1, E_smul, E_sgn, mul_zero]

/-- A Boolean function with `f̂({i}) = 1` is the dictator `x_i`. -/
theorem eq_sgn_of_fc_singleton_eq_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {i : ι}
    (h : fc f {i} = 1) : ∀ x, f x = sgn (x i) := by
  have hle : ∀ x, f x * chi {i} x ≤ 1 := by
    intro x
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  intro x
  by_contra hne
  have hlt : f x * chi {i} x < 1 := by
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (h1.trans h2.symm) hne
  have h3 := E_lt_of_le_of_lt (g := fun _ => (1 : ℝ)) hle x hlt
  rw [E_const] at h3
  unfold fc at h
  linarith

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# The scalar functions `D`, `φ`, `ω` (blueprint F3, A6)

Contracts: elementary properties of `D(t) = √(1 + √(1 - t²))`, the series bounds for `φ = 1 - D/√2`
((M) Lemma 7.1), and the quadratic minorant of `ω(t) = √(1 + √(1 - t))` ((M) Lemma 7.7) with the numerical
constant `κ(1/16) ≤ 27/100` ((C) `scalar_checks.py`: `κ(1/16) < 0.262147831353`).

## Proof notes

* **Series bounds.** Instead of the binomial series we use the algebraic description of `w = φ(x)`:
  for `|x| ≤ 1` put `u = √(1 - x²)` and `v = D(x)/√2 = √((1+u)/2) = 1 - w`. Then `u = 2v² - 1` and
  `x² = 1 - u² = 4w(2-w)(1-w)² =: y(w)`, with `0 ≤ w ≤ 1 - 1/√2 < 3/10` (`phi_facts`).
  With `P(y) = c₁y + c₂y² + c₃y³` one has the polynomial identities
  `w - P(y(w)) = w⁴ R(w)` and `P(y(w)) + τ₃ y(w)³ - w = w³ (A(w) - 32√2 M(w))`, where
  `M = (2-w)³(1-w)⁶`, `A = (835/16) M - w R` and `τ₃ = 835/1024 - √2/2`. The lower bound is `R ≥ 0` on
  `[0, 3/10]`. For the upper bound, `A² - 2048 M² = (2(1-w)² - 1) Q(w)` with `2(1-w)² - 1 = u ≥ 0`, so
  `A ≥ 0` and `Q ≥ 0` on `[0, 3/10]` give `A ≥ 32√2 M`. The positivity of `R`, `A`, `Q` on `[0, 3/10]`
  is certified by their Bernstein expansions (all coefficients positive), checked by `ring`.
* **Quadratic minorant.** With `a = √(1-μ)`, `b = √(1-t)`, `A = √(1+a) = ω(μ)`, `B = √(1+b) = ω(t)`:
  `4aA (ω(t) - [ω(μ) + ω'(μ)(t-μ) - κ(t-μ)²]) = (A - B)² F` with
  `F = 4κ aA (A+B)²(a+b)² - (3A² + 2AB + B² - 2)`, and `F ≥ 0` for `a ≥ 121/125` (which follows from `μ ≤ 1/16`) and
  `κ = 27/100` (`omega_key_poly`; at `t = 1` the condition `F ≥ 0` is exactly `κ(μ) ≤ κ`).
-/

namespace QStab

open Real

/-! ## `D` -/

theorem D_neg (t : ℝ) : Spec.D (-t) = Spec.D t := by
  simp only [Spec.D, neg_sq]

theorem D_abs (t : ℝ) : Spec.D |t| = Spec.D t := by
  simp only [Spec.D, sq_abs]

theorem D_zero : Spec.D 0 = Real.sqrt 2 := by
  norm_num [Spec.D]

theorem D_nonneg (t : ℝ) : 0 ≤ Spec.D t := by
  exact Real.sqrt_nonneg _

theorem D_le_sqrt_two (t : ℝ) : Spec.D t ≤ Real.sqrt 2 := by
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg t]
  linarith

/-- `D(t) < √2` for `0 < |t| ≤ 1`. -/
theorem D_lt_sqrt_two {t : ℝ} (h0 : 0 < |t|) (h1 : |t| ≤ 1) : Spec.D t < Real.sqrt 2 := by
  unfold Spec.D
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have ht2' : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  apply Real.sqrt_lt_sqrt (by positivity)
  have : Real.sqrt (1 - t ^ 2) < 1 := by
    calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt ht2' (by linarith)
      _ = 1 := Real.sqrt_one
  linarith

/-- `D(t) = √((1+t)/2) + √((1-t)/2)` on `[-1, 1]`. -/
theorem D_eq_add_sqrt {t : ℝ} (h1 : |t| ≤ 1) :
    Spec.D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  have ha : 0 ≤ (1 + t) / 2 := by linarith
  have hb : 0 ≤ (1 - t) / 2 := by linarith
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hP : Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2) = Real.sqrt (1 - t ^ 2) / 2 := by
    rw [← Real.sqrt_mul ha, show (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  unfold Spec.D
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) * hA + (-1 : ℝ) * hB + (-2 : ℝ) * hP

/-- `D` is strictly concave on `[-1, 1]`. -/
theorem D_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (-1) 1) Spec.D := by
  -- `t ↦ √((1 + c t)/2)` is strictly concave on `[-1, 1]` for `c = ±1` (`√` composed with an
  -- injective affine map), and `D` is the sum of the two on `[-1, 1]`.
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => Real.sqrt ((1 + c * t) / 2)) := by
    intro c hc
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hcx : 0 ≤ (1 + c * x) / 2 := by
      rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
    have hcy : 0 ≤ (1 + c * y) / 2 := by
      rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
    have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
      intro h
      apply hxy
      rcases hc with rfl | rfl <;> linarith
    have := Real.strictConcaveOn_sqrt.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
      linear_combination (-1 / 2 : ℝ) * hab
    rw [e]
    exact this
  have h := (key 1 (Or.inl rfl)).add (key (-1) (Or.inr rfl))
  refine h.congr ?_
  intro t ht
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact (D_eq_add_sqrt (abs_le.mpr ⟨ht.1, ht.2⟩)).symm

/-- `D` is antitone on `[0, 1]`. -/
theorem D_antitoneOn : AntitoneOn Spec.D (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha.1 hb.1)]
  linarith

/-- `D(x) = ω(x²)`. -/
theorem D_eq_omega_sq (x : ℝ) : Spec.D x = omega (x ^ 2) := by
  rfl

/-! ## Series bounds for `φ` ((M) Lemma 7.1) -/

/-- Algebraic description of `w = φ(x)` for `|x| ≤ 1`: `0 ≤ w ≤ 3/10`, `x² = 4w(2-w)(1-w)²`, and
`2(1-w)² - 1 = √(1 - x²) ≥ 0`. -/
private lemma phi_facts {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ phi x ∧ phi x ≤ 3 / 10 ∧ x ^ 2 = 4 * phi x * (2 - phi x) * (1 - phi x) ^ 2 ∧
      0 ≤ 2 * (1 - phi x) ^ 2 - 1 := by
  have hx2 : x ^ 2 ≤ 1 := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hu0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv0 : 0 ≤ Spec.D x / Real.sqrt 2 := by unfold Spec.D; positivity
  have hv2 : (Spec.D x / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - x ^ 2)) / 2 := by
    rw [div_pow, hs2]
    unfold Spec.D
    rw [Real.sq_sqrt (by positivity)]
  have hphi : phi x = 1 - Spec.D x / Real.sqrt 2 := rfl
  rw [hphi]
  generalize Real.sqrt (1 - x ^ 2) = u at hu0 hu2 hu1 hv2
  generalize Spec.D x / Real.sqrt 2 = v at hv0 hv2
  have hv1 : v ≤ 1 := by nlinarith
  have hv7 : 7 / 10 ≤ v := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hu : u = 2 * v ^ 2 - 1 := by linarith
    subst hu
    linear_combination hu2
  · nlinarith

/-- `R(w) ≥ 0` on `[0, 3/10]`, where `w - P(y(w)) = w⁴ R(w)` (Bernstein expansion on `[0, 3/10]`). -/
private lemma phi_R_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 =
      (1787500000/2187 : ℝ) * (3/10 - w) ^ 8 +
      (11976250000/2187 : ℝ) * w * (3/10 - w) ^ 7 +
      (11739812500/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 6 +
      (59381225000/2187 : ℝ) * w ^ 3 * (3/10 - w) ^ 5 +
      (62786781875/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 4 +
      (14211559375/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 3 +
      (72629159725/8748 : ℝ) * w ^ 6 * (3/10 - w) ^ 2 +
      (4434308170/2187 : ℝ) * w ^ 7 * (3/10 - w) +
      (845253083/3888 : ℝ) * w ^ 8 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- `A(w) ≥ 0` on `[0, 3/10]`, where `A = (835/16) M - w R` (Bernstein expansion on `[0, 3/10]`). -/
private lemma phi_A_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 =
      (417500000000/19683 : ℝ) * (3/10 - w) ^ 9 +
      (311337500000/2187 : ℝ) * w * (3/10 - w) ^ 8 +
      (308785000000/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 7 +
      (4809725750000/6561 : ℝ) * w ^ 3 * (3/10 - w) ^ 6 +
      (1777848400000/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 5 +
      (436389961250/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 4 +
      (1918996700000/6561 : ℝ) * w ^ 6 * (3/10 - w) ^ 3 +
      (199755744350/2187 : ℝ) * w ^ 7 * (3/10 - w) ^ 2 +
      (12041167960/729 : ℝ) * w ^ 8 * (3/10 - w) +
      (51771557959/39366 : ℝ) * w ^ 9 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- `Q(w) ≥ 0` on `[0, 3/10]`, where `A² - 2048 M² = (2(1-w)² - 1) Q` (Bernstein expansion on
`[0, 3/10]`). -/
private lemma phi_Q_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 =
      (432342500000000000000/43046721 : ℝ) * (3/10 - w) ^ 16 +
      (5356419125000000000000/43046721 : ℝ) * w * (3/10 - w) ^ 15 +
      (10369457904687500000000/14348907 : ℝ) * w ^ 2 * (3/10 - w) ^ 14 +
      (112417182865000000000000/43046721 : ℝ) * w ^ 3 * (3/10 - w) ^ 13 +
      (282918735775468750000000/43046721 : ℝ) * w ^ 4 * (3/10 - w) ^ 12 +
      (175259530575237500000000/14348907 : ℝ) * w ^ 5 * (3/10 - w) ^ 11 +
      (746350443875220312500000/43046721 : ℝ) * w ^ 6 * (3/10 - w) ^ 10 +
      (825453214724892125000000/43046721 : ℝ) * w ^ 7 * (3/10 - w) ^ 9 +
      (79868616538645412500000/4782969 : ℝ) * w ^ 8 * (3/10 - w) ^ 8 +
      (494467699787564742500000/43046721 : ℝ) * w ^ 9 * (3/10 - w) ^ 7 +
      (267776585787323470015625/43046721 : ℝ) * w ^ 10 * (3/10 - w) ^ 6 +
      (37650600804518582862500/14348907 : ℝ) * w ^ 11 * (3/10 - w) ^ 5 +
      (72753261120075681408125/86093442 : ℝ) * w ^ 12 * (3/10 - w) ^ 4 +
      (8645750485199775287500/43046721 : ℝ) * w ^ 13 * (3/10 - w) ^ 3 +
      (1906581766625535079025/57395628 : ℝ) * w ^ 14 * (3/10 - w) ^ 2 +
      (147012786720223500815/43046721 : ℝ) * w ^ 15 * (3/10 - w) +
      (56612230175225945167/344373768 : ℝ) * w ^ 16 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- From `A² - 2048 M² = m Q` with `A, m, Q ≥ 0`: `32 √2 M ≤ A`. -/
private lemma phi_sqrt_two_step {Ap Mp m Qp : ℝ} (hA : 0 ≤ Ap) (hm : 0 ≤ m) (hQ : 0 ≤ Qp)
    (hid : Ap ^ 2 - 2048 * Mp ^ 2 = m * Qp) : 32 * Real.sqrt 2 * Mp ≤ Ap := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (32 * Real.sqrt 2 * Mp) ^ 2 ≤ Ap ^ 2 := by
    have : (32 * Real.sqrt 2 * Mp) ^ 2 = 2048 * Mp ^ 2 := by
      rw [mul_pow, mul_pow, hs2]; ring
    rw [this]
    nlinarith [mul_nonneg hm hQ]
  exact le_of_sq_le_sq hsq hA

/-- `τ₃ = 835/1024 - √2/2`. -/
theorem tau3_eq_sqrt_two : tau3 = 835 / 1024 - Real.sqrt 2 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have h12 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs0.ne' two_ne_zero]
    nlinarith [hs2]
  unfold tau3
  rw [h12]
  simp only [c1, c2, c3]
  push_cast
  ring

/-- Lower bound by the first three (positive) terms of the series `φ(x) = Σ_k c_k x^{2k}`. -/
theorem phi_ge_partial {x : ℝ} (hx : |x| ≤ 1) :
    (c1 : ℝ) * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6 ≤ phi x := by
  obtain ⟨hw0, hw1, hxw, -⟩ := phi_facts hx
  have hR := phi_R_nonneg hw0 hw1
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [h4, h6, hxw]
  generalize phi x = w at hw0 hw1 hR ⊢
  simp only [c1, c2, c3]
  push_cast
  -- `w - P(y(w)) = w⁴ R(w)`
  linear_combination mul_nonneg (pow_nonneg hw0 4) hR

/-- Upper bound with the tail `Σ_{k ≥ 4} c_k x^{2k} ≤ τ₃ x⁶`. -/
theorem phi_le_partial_add_tail {x : ℝ} (hx : |x| ≤ 1) :
    phi x ≤ (c1 : ℝ) * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6 + tau3 * x ^ 6 := by
  obtain ⟨hw0, hw1, hxw, hm⟩ := phi_facts hx
  have hA := phi_A_nonneg hw0 hw1
  have hQ := phi_Q_nonneg hw0 hw1
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [h4, h6, hxw, tau3_eq_sqrt_two]
  generalize phi x = w at hw0 hw1 hA hQ hm ⊢
  simp only [c1, c2, c3]
  push_cast
  have hK := phi_sqrt_two_step (Mp := (2 - w) ^ 3 * (1 - w) ^ 6) hA hm hQ (by ring)
  -- `P(y(w)) + τ₃ y(w)³ - w = w³ (A(w) - 32√2 M(w))`
  linear_combination mul_nonneg (pow_nonneg hw0 3) (sub_nonneg.2 hK)

/-- `0 ≤ τ₃ ≤ tauU`. -/
theorem tau3_nonneg_le_tauU : 0 ≤ tau3 ∧ tau3 ≤ tauU := by
  have hlo : (14142135 / 10 ^ 7 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 ≤ 835 / 512 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  rw [tau3_eq_sqrt_two]
  constructor
  · linarith
  · simp only [tauU, c1, c2, c3]
    push_cast
    linarith

/-! ## The quadratic minorant of `ω` ((M) Lemma 7.7) -/

/-- `ω` decreases with slope at least `1/(4√2)`: for `0 ≤ μ ≤ ν ≤ 1`, `ω(μ) - ω(ν) ≥ (ν - μ)/(4√2)`. -/
theorem omega_sub_ge {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (hν : ν ≤ 1) :
    (ν - μ) / (4 * Real.sqrt 2) ≤ omega μ - omega ν := by
  -- With `a = √(1-μ) ≥ b = √(1-ν)`, `A = √(1+a)`, `B = √(1+b)`:
  -- `ν - μ = (A - B)(A + B)(a + b)` and `(A + B)(a + b) ≤ 2√2 · 2`.
  unfold omega
  have ha2 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (1 - ν) ^ 2 = 1 - ν := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ Real.sqrt (1 - μ) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (1 - ν) := Real.sqrt_nonneg _
  have hba : Real.sqrt (1 - ν) ≤ Real.sqrt (1 - μ) := Real.sqrt_le_sqrt (by linarith)
  have ha1 : Real.sqrt (1 - μ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  generalize Real.sqrt (1 - μ) = a at *
  generalize Real.sqrt (1 - ν) = b at *
  have hA2 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hA0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt (1 + b) := Real.sqrt_nonneg _
  have hBA : Real.sqrt (1 + b) ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
  have hAs : Real.sqrt (1 + a) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  generalize Real.sqrt (1 + a) = A at *
  generalize Real.sqrt (1 + b) = B at *
  rw [div_le_iff₀ (by positivity)]
  have hdiff : ν - μ = (A - B) * ((A + B) * (a + b)) := by
    have e1 : ν - μ = a ^ 2 - b ^ 2 := by linarith
    have e2 : a = A ^ 2 - 1 := by linarith
    have e3 : b = B ^ 2 - 1 := by linarith
    rw [e1, e2, e3]; ring
  rw [hdiff]
  have h1 : (A + B) * (a + b) ≤ 4 * Real.sqrt 2 := by
    have hAB : A + B ≤ 2 * Real.sqrt 2 := by linarith
    have hab : a + b ≤ 2 := by linarith
    calc (A + B) * (a + b) ≤ (2 * Real.sqrt 2) * (a + b) :=
          mul_le_mul_of_nonneg_right hAB (by linarith)
      _ ≤ (2 * Real.sqrt 2) * 2 := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = 4 * Real.sqrt 2 := by ring
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- The key polynomial inequality behind the quadratic minorant: with `a ≥ 121/125`, `b = B² - 1 ≥ 0`,
`A ≥ 7/5`, `4κ a A (A+B)² (a+b)² ≥ 3A² + 2AB + B² - 2` for `κ = 27/100`. -/
private lemma omega_key_poly {a b A B : ℝ} (ha_low : 121 / 125 ≤ a) (hb0 : 0 ≤ b)
    (hA0 : 0 ≤ A) (hA_low : 7 / 5 ≤ A) (hB1 : 1 ≤ B) (eb : b = B ^ 2 - 1) :
    0 ≤ 4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 - (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2) := by
  have ha0 : 0 ≤ a := by linarith
  have ha3 : (121 / 125 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_low 3
  have ha2 : (121 / 125 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha_low 2
  -- first bracket: the `t = 1` endpoint, i.e. `κ(μ) ≤ 27/100`
  have k1 : 0 ≤ 4 * (27 / 100) * a ^ 3 * A * (A + 1) - (3 * A - 1) := by
    have h := mul_le_mul_of_nonneg_right ha3 (by positivity : (0 : ℝ) ≤ 4 * (27 / 100) * A * (A + 1))
    nlinarith [mul_nonneg (sub_nonneg.2 hA_low) (sub_nonneg.2 hA_low)]
  -- second bracket
  have k2 : 0 ≤ 4 * (27 / 100) * a ^ 3 * A * (2 * A + B + 1) - 2 * A := by
    have h1 : (24 / 5 : ℝ) ≤ 2 * A + B + 1 := by linarith
    have h2 : (121 / 125 : ℝ) ^ 3 * (24 / 5) ≤ a ^ 3 * (2 * A + B + 1) :=
      mul_le_mul ha3 h1 (by norm_num) (by positivity)
    have h3 : 0 ≤ 4 * (27 / 100) * (a ^ 3 * (2 * A + B + 1)) - 2 := by nlinarith
    have h4 := mul_nonneg hA0 h3
    linarith
  -- third bracket
  have k3 : 0 ≤ 8 * (27 / 100) * a ^ 2 * A * (A + B) ^ 2 - 1 := by
    have hAB : (12 / 5 : ℝ) ≤ A + B := by linarith
    have hAB2 : (12 / 5 : ℝ) ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ (by norm_num) hAB 2
    have h1 : (121 / 125 : ℝ) ^ 2 * (7 / 5) ≤ a ^ 2 * A :=
      mul_le_mul ha2 hA_low (by norm_num) (by positivity)
    have h2 : (121 / 125 : ℝ) ^ 2 * (7 / 5) * (12 / 5) ^ 2 ≤ a ^ 2 * A * (A + B) ^ 2 :=
      mul_le_mul h1 hAB2 (by norm_num) (by positivity)
    nlinarith
  have dec : 4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 - (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2) =
      (A + 1) * (4 * (27 / 100) * a ^ 3 * A * (A + 1) - (3 * A - 1)) +
      (B - 1) * (4 * (27 / 100) * a ^ 3 * A * (2 * A + B + 1) - 2 * A) +
      b * (8 * (27 / 100) * a ^ 2 * A * (A + B) ^ 2 - 1) +
      4 * (27 / 100) * a * A * (A + B) ^ 2 * b ^ 2 := by
    rw [eb]; ring
  rw [dec]
  have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) k1
  have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ B - 1) k2
  have t3 := mul_nonneg hb0 k3
  have t4 : 0 ≤ 4 * (27 / 100) * a * A * (A + B) ^ 2 * b ^ 2 := by positivity
  linarith

/-- The quadratic minorant with `κ(1/16) ≤ 27/100`: for `0 ≤ μ ≤ 1/16` and `0 ≤ t ≤ 1`,
`ω(t) ≥ ω(μ) + ω'(μ)(t - μ) - (27/100)(t - μ)²`. -/
theorem omega_quadratic_minorant {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 16) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    omega μ + omegaDeriv μ * (t - μ) - 27 / 100 * (t - μ) ^ 2 ≤ omega t := by
  -- (`0 ≤ μ` and `0 ≤ t` are not needed by the argument below.)
  have _hnn := And.intro hμ0 ht0
  unfold omega omegaDeriv
  have ha2 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hb0 : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
  have ha_low : 121 / 125 ≤ Real.sqrt (1 - μ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  generalize Real.sqrt (1 - μ) = a at *
  generalize Real.sqrt (1 - t) = b at *
  have hA2 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hA0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt (1 + b) := Real.sqrt_nonneg _
  generalize Real.sqrt (1 + a) = A at *
  generalize Real.sqrt (1 + b) = B at *
  have hA_low : 7 / 5 ≤ A := by nlinarith
  have hB1 : 1 ≤ B := by nlinarith
  have ea : a = A ^ 2 - 1 := by linarith
  have eb : b = B ^ 2 - 1 := by linarith
  have hF := omega_key_poly ha_low hb0 hA0 hA_low hB1 eb
  have htm : t - μ = a ^ 2 - b ^ 2 := by linarith
  rw [htm]
  have hpos : 0 < 4 * a * A := by
    have : 0 < a := by linarith
    have : 0 < A := by linarith
    positivity
  -- `4aA (ω(t) - minorant) = (A - B)² F`
  have key : 4 * a * A * (B - (A + -1 / (4 * a * A) * (a ^ 2 - b ^ 2) -
      27 / 100 * (a ^ 2 - b ^ 2) ^ 2)) =
      (A - B) ^ 2 * (4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 -
        (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2)) := by
    field_simp
    rw [ea, eb]
    ring
  have h := mul_nonneg (sq_nonneg (A - B)) hF
  rw [← key] at h
  have h' := nonneg_of_mul_nonneg_right h hpos
  linarith

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# The bulk certificate: the bisection tree and its kernel check

The shape of the branch-and-bound tree of `refs/check/programs/small_noise.py` (`l` = leaf, `n` = split),
983 nodes (492 leaves: 404 accepted by `glow > 0`, 88 excluded by the low-influence cap), depth 16; generated
by replaying the program (not trusted: the checker recomputes every box and test).

`bulk_cert`: the checker `bulkCheck` accepts the tree, by `decide +kernel` (the file imports only Lean core and
the computable checker, no Mathlib).
-/

set_option autoImplicit false

namespace QStab.Cert.Bulk

open QStab.Cert BTree

/-- The bisection tree of `small_noise.py`. -/
def bulkTree : BTree :=
  (n (n (n l l) l) (n (n (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l (n (n l (n (n
    l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l
    l) (n l l))))) (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l)
    (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l))
    l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n
    (n (n l l) (n l l)) l)) l)) l))) (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l
    (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l) (n l l)) l) (n (n
    (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l
    l)) l)) l)) l)))) l) (n (n (n (n (n (n (n l l) (n l l)) (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l
    l))))) (n (n (n l l) l) (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n
    l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l))
    l)) l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l)
    (n (n (n l l) (n l l)) l)) l)) l))) (n (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n
    l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))))) (n (n (n (n (n (n (n (n l l) (n l l)) l) (n (n
    (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n (n (n l l) (n l l)) l) (n (n (n l l) (n l
    l)) l)) l)) l)))) l))) (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) l))) (n (n (n (n (n (n l l) (n l
    l)) (n (n l (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l))))) (n l (n (n l (n (n l l) (n l l))) (n
    l (n (n l l) (n l l))))))) (n (n (n l l) l) (n (n l (n (n l (n (n l l) l)) (n l l))) (n l (n (n l l) (n l
    l)))))) (n (n (n (n (n (n (n (n (n (n l l) (n l l)) l) (n l l)) l) (n (n (n l l) (n l l)) l)) l) (n (n (n
    (n (n l l) (n l l)) l) (n (n (n l l) (n l l)) l)) l)) l) (n (n (n (n (n (n (n l l) (n l l)) l) (n (n (n l
    l) (n l l)) l)) l) (n (n (n (n (n l l) l) (n l (n l l))) (n l (n (n l l) (n l l)))) l)) l))) (n (n (n l l)
    (n l l)) (n (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) (n l l)))) (n (n (n (n (n (n l l) (n l l)) l)
    (n (n (n l l) (n l l)) l)) l) (n (n (n (n l (n (n l l) (n l l))) (n l (n (n l l) l))) l) (n (n (n l l) (n
    l l)) (n l (n l l)))))) (n (n (n (n l l) (n l l)) (n (n l (n (n l (n (n l l) l)) (n l l))) (n l (n (n l l)
    l)))) (n l (n (n l l) (n l l))))))))) (n (n (n (n l l) l) (n (n l (n (n l (n (n l l) (n (n l l) l))) (n l
    (n l l)))) (n l (n (n l l) (n l l))))) (n l (n (n l (n l l)) (n l (n l (n l l))))))))

/-- The checker accepts the bisection tree (kernel computation, about 14 s). -/
theorem bulk_cert : bulkCheck bulkTree = true := by decide +kernel

end QStab.Cert.Bulk

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.KernelEval`: Pure-Core Kernel & Band Evaluators for Adel's `[0.90, 1]` Proof

Pure Lean 4 core (`YuHalf.Cert.Ball96` and `YuHalf.Cert.Jet` only — zero Mathlib imports).
Implements the exact rational parameters (`L`, `U`, `V`, `BandSpec`, `allBands`) and certified
interval/jet evaluators (`eta0Arb`, `sArb`, `KOdeArb`, `dOverS2Arb`, `bArb`, `GArb`, `GTaylor4`,
`GJet`, `psiJet`, `psiVal`, `gtildeVal`, `KdRArb`, `KdAbArb`, `GDerivPt`, `GDerivSafe`,
`GValEncl`, `shEnclNonneg`, `quadMinInterval`, `CornerConsts`, `precomputeCornerConsts`)
matching `refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 66–425).
-/

namespace YuHalf.Cert.KernelEval

/-- Rational pair `(num, den)` with integer numerator and natural denominator. -/
structure RatPair where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

def RatPair.toB (p : RatPair) : B :=
  B.ofRat p.num p.den

/-- Specification of one `d`-band `[d_lo, d_hi] ⊆ [0, 0.05]` with exact rational `(α, μ, Λ)`. -/
structure BandSpec where
  name : String
  dLo  : RatPair
  dHi  : RatPair
  al   : RatPair
  mu   : RatPair
  lam  : RatPair
  deriving Repr, DecidableEq

/-! ## Exact Kernel Parameters and 19-Band Partition -/

/-- `L = 672 / 1000`. -/
def cL : B := B.ofRat 672 1000

/-- `U = -174 / 1000`. -/
def cU : B := B.ofRat (-174) 1000

/-- `V = 197 / 1000`. -/
def cV : B := B.ofRat 197 1000

/-- `4 L`. -/
def fourL : B := B.mul B.four cL

/-- `2 L`. -/
def twoL : B := B.mul B.two cL

/-- Exact 19-band partition covering `d ∈ (0, 0.05]` (`ρ ∈ [0.90, 1)`). -/
def allBands : List BandSpec := [
  ⟨"B0a", ⟨0, 1⟩,       ⟨1, 100000⟩,  ⟨808, 1000⟩, ⟨8061, 10000⟩, ⟨815, 1000⟩⟩,
  ⟨"B0b", ⟨1, 100000⟩,  ⟨5, 100000⟩,  ⟨808, 1000⟩, ⟨8086, 10000⟩, ⟨820, 1000⟩⟩,
  ⟨"B0c", ⟨5, 100000⟩,  ⟨15, 100000⟩, ⟨808, 1000⟩, ⟨8118, 10000⟩, ⟨825, 1000⟩⟩,
  ⟨"B0d", ⟨15, 100000⟩, ⟨3, 10000⟩,   ⟨808, 1000⟩, ⟨8159, 10000⟩, ⟨830, 1000⟩⟩,
  ⟨"B1a", ⟨3, 10000⟩,   ⟨6, 10000⟩,   ⟨808, 1000⟩, ⟨8199, 10000⟩, ⟨835, 1000⟩⟩,
  ⟨"B1b", ⟨6, 10000⟩,   ⟨12, 10000⟩,  ⟨808, 1000⟩, ⟨8255, 10000⟩, ⟨845, 1000⟩⟩,
  ⟨"B2a", ⟨12, 10000⟩,  ⟨22, 10000⟩,  ⟨808, 1000⟩, ⟨8334, 10000⟩, ⟨860, 1000⟩⟩,
  ⟨"B2b", ⟨22, 10000⟩,  ⟨35, 10000⟩,  ⟨808, 1000⟩, ⟨8427, 10000⟩, ⟨875, 1000⟩⟩,
  ⟨"B3",  ⟨35, 10000⟩,  ⟨50, 10000⟩,  ⟨808, 1000⟩, ⟨8518, 10000⟩, ⟨890, 1000⟩⟩,
  ⟨"B4",  ⟨50, 10000⟩,  ⟨90, 10000⟩,  ⟨74, 100⟩,   ⟨8624, 10000⟩, ⟨960, 1000⟩⟩,
  ⟨"B5",  ⟨90, 10000⟩,  ⟨140, 10000⟩, ⟨72, 100⟩,   ⟨8810, 10000⟩, ⟨970, 1000⟩⟩,
  ⟨"B6",  ⟨140, 10000⟩, ⟨200, 10000⟩, ⟨70, 100⟩,   ⟨8988, 10000⟩, ⟨1000, 1000⟩⟩,
  ⟨"B7",  ⟨200, 10000⟩, ⟨260, 10000⟩, ⟨70, 100⟩,   ⟨9160, 10000⟩, ⟨970, 1000⟩⟩,
  ⟨"B8",  ⟨260, 10000⟩, ⟨320, 10000⟩, ⟨68, 100⟩,   ⟨9305, 10000⟩, ⟨1000, 1000⟩⟩,
  ⟨"B9",  ⟨320, 10000⟩, ⟨370, 10000⟩, ⟨68, 100⟩,   ⟨9432, 10000⟩, ⟨990, 1000⟩⟩,
  ⟨"B10", ⟨370, 10000⟩, ⟨420, 10000⟩, ⟨68, 100⟩,   ⟨9528, 10000⟩, ⟨975, 1000⟩⟩,
  ⟨"B11", ⟨420, 10000⟩, ⟨460, 10000⟩, ⟨68, 100⟩,   ⟨9616, 10000⟩, ⟨980, 1000⟩⟩,
  ⟨"B12", ⟨460, 10000⟩, ⟨485, 10000⟩, ⟨68, 100⟩,   ⟨9682, 10000⟩, ⟨985, 1000⟩⟩,
  ⟨"B13", ⟨485, 10000⟩, ⟨500, 10000⟩, ⟨68, 100⟩,   ⟨9722, 10000⟩, ⟨985, 1000⟩⟩
]

/-! ## Cancellation-Free Kernel & Auxiliary Functions -/

/-- `η₀(d) = √d - d / (1 + √(1 - d)) = √d + √(1 - d) - 1` on `d ∈ [0, 1]`. -/
def eta0Arb (d : B) : B :=
  if B.exactEq d B.zero then B.zero
  else B.sub (B.sqrtNonneg d) (B.div d (B.add B.one (B.sqrtNonneg (B.sub B.one d))))

/-- `s(d) = 2 η₀(d) = b(d)` on `d ∈ [0, 1]`. -/
def sArb (d : B) : B :=
  B.mul B.two (eta0Arb d)

/-- `K_ode(d) = 4 d (1 - d) / s(d)² = (1 - d) / (1 - √d / (1 + √(1 - d)))²` (with limit `1` at `d = 0`). -/
def KOdeArb (d : B) : B :=
  if B.exactEq d B.zero then B.one
  else
    let den := B.sub B.one (B.div (B.sqrtNonneg d) (B.add B.one (B.sqrtNonneg (B.sub B.one d))))
    B.div (B.sub B.one d) (B.sq den)

/-- `d / s(d)² = 1 / (4 (1 - √d / (1 + √(1 - d)))²)` (with limit `1/4` at `d = 0`). -/
def dOverS2Arb (d : B) : B :=
  if B.exactEq d B.zero then B.ofRat 1 4
  else
    let den := B.sub B.one (B.div (B.sqrtNonneg d) (B.add B.one (B.sqrtNonneg (B.sub B.one d))))
    B.div B.one (B.mul B.four (B.sq den))

/-- `b(p) = 2 (√p + √(1 - p) - 1)` on `p ∈ [0, 1]`. -/
def bArb (p : B) : B :=
  B.mul B.two (B.sub (B.add (B.sqrtNonneg p) (B.sqrtNonneg (B.sub B.one p))) B.one)

/-- Asymmetric test kernel `G(p) = b(p) · (1 + (2p - 1) / (1 + b(p) · (L + U b(p) + V b(p)²)))`. -/
def GArb (p : B) : B :=
  let h := bArb p
  let poly := B.add cL (B.add (B.mul cU h) (B.mul cV (B.sq h)))
  let den := B.add B.one (B.mul h poly)
  let num := B.sub (B.mul B.two p) B.one
  B.mul h (B.add B.one (B.div num den))

/-- Order-4 normalized Taylor jet `[G, G', G''/2!, G'''/3!, G''''/4!]` on `p ∈ (0, 1)`. -/
def GTaylor4 (p : B) : Jet4 :=
  let pj : Jet4 := Jet4.var p
  let om : Jet4 := ⟨B.sub B.one p, B.neg B.one, B.zero, B.zero, B.zero⟩
  let sp := Jet4.sqrt pj
  let som := Jet4.sqrt om
  let h := Jet4.scale B.two (Jet4.addConst (B.neg B.one) (Jet4.add sp som))
  let h2 := Jet4.mul h h
  let lam := Jet4.addConst cL (Jet4.add (Jet4.scale cU h) (Jet4.scale cV h2))
  let hlam := Jet4.mul h lam
  let den := Jet4.addConst B.one hlam
  let num : Jet4 := ⟨B.sub (B.mul B.two p) B.one, B.two, B.zero, B.zero, B.zero⟩
  let frac := Jet4.div num den
  let fac := Jet4.addConst B.one frac
  Jet4.mul h fac

/-- Order-2 normalized Taylor jet `[G, G', G''/2!]` on `p ∈ (0, 1)`. -/
def GTaylor2 (p : B) : Jet2 :=
  let pj : Jet2 := Jet2.var p
  let om : Jet2 := ⟨B.sub B.one p, B.neg B.one, B.zero⟩
  let sp := Jet2.sqrt pj
  let som := Jet2.sqrt om
  let h := Jet2.scale B.two (Jet2.addConst (B.neg B.one) (Jet2.add sp som))
  let h2 := Jet2.mul h h
  let lam := Jet2.addConst cL (Jet2.add (Jet2.scale cU h) (Jet2.scale cV h2))
  let hlam := Jet2.mul h lam
  let den := Jet2.addConst B.one hlam
  let num : Jet2 := ⟨B.sub (B.mul B.two p) B.one, B.two, B.zero⟩
  let frac := Jet2.div num den
  let fac := Jet2.addConst B.one frac
  Jet2.mul h fac

/-- `(G(p), G'(p), G''(p))` on `p` strictly inside `(0, 1)`. -/
def GJet (p : B) : B × B × B :=
  let j := GTaylor2 p
  (j.c0, j.c1, B.mul B.two j.c2)

/-- Exact `(ψ(t), ψ'(t), ψ''(t))` for `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
def psiJet (t : B) : B × B × B :=
  let tj : Jet2 := Jet2.var t
  let om : Jet2 := ⟨B.sub B.one (B.sq t), B.neg (B.mul B.two t), B.neg B.one⟩
  let sq := Jet2.sqrt om
  let den1 := Jet2.addConst B.one sq
  let frac1 := Jet2.div ⟨B.mul B.two t, B.two, B.zero⟩ den1
  let beta := Jet2.addConst B.two (Jet2.neg frac1)
  let h := Jet2.mul tj beta
  let h2 := Jet2.mul h h
  let lam := Jet2.addConst cL (Jet2.add (Jet2.scale cU h) (Jet2.scale cV h2))
  let t1 := Jet2.div (Jet2.scale twoL (Jet2.addConst B.two beta)) den1
  let b2 := Jet2.mul beta beta
  let b3 := Jet2.mul b2 beta
  let t2 := Jet2.mul b3 (Jet2.addConst cU (Jet2.scale cV h))
  let t3 := Jet2.mul (Jet2.scale B.two beta) (Jet2.addConst (B.neg B.one) (Jet2.scale twoL lam))
  let num := Jet2.add (Jet2.sub t1 t2) t3
  let hl := Jet2.mul h lam
  let res := Jet2.div num (Jet2.addConst B.one hl)
  (res.c0, res.c1, B.mul B.two res.c2)

/-- Cancellation-free `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
def psiVal (t : B) : B :=
  let sq := B.sqrt (B.sub B.one (B.sq t))
  let den1 := B.add B.one sq
  let beta := B.sub B.two (B.div (B.mul B.two t) den1)
  let h := B.mul t beta
  let lam := B.add cL (B.mul h (B.add cU (B.mul cV h)))
  let t1 := B.div (B.mul twoL (B.add B.two beta)) den1
  let b3 := B.mul beta (B.sq beta)
  let t2 := B.mul b3 (B.add cU (B.mul cV h))
  let t3 := B.mul (B.mul B.two beta) (B.sub (B.mul twoL lam) B.one)
  B.div (B.add (B.sub t1 t2) t3) (B.add B.one (B.mul h lam))

/-- Cancellation-free `gtilde(t) = G(1 - t²) / t = 4 - 4 t (L + 1/(1 + √(1 - t²)) - t ψ(t)/4)`. -/
def gtildeVal (t : B) : B :=
  let sq := B.sqrt (B.sub B.one (B.sq t))
  let inner := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul t (psiVal t)) B.four)
  B.sub B.four (B.mul (B.mul B.four t) inner)

/-- `K_d(r², 1, d)` for `r ≥ 0` without square-rooting zero-containing balls when `d ∈ (0, 1/2], r < 1`. -/
def KdRArb (r d : B) : B :=
  let r2 := B.sq r
  let m := B.add r2 (B.mul (B.mul d (B.sub B.one d)) (B.sq (B.sub B.one r2)))
  let sm := B.sqrt m
  let d1 := B.add sm r
  let d2 := B.add (B.add (B.sqrt (B.add (B.add r2 B.one) (B.mul B.two sm))) r) B.one
  B.div B.one (B.mul d1 d2)

/-- `K_d(a, b, d)` for `0 ≤ a ≤ b ≤ 1` with `b > 0`, safe at `a = 0` for `d ∈ (0, 1/2]`. -/
def KdAbArb (a b d : B) : B :=
  let ab := B.mul a b
  let m := B.add ab (B.mul (B.mul d (B.sub B.one d)) (B.sq (B.sub b a)))
  let sm := B.sqrtNonneg m
  let sa := B.sqrtNonneg a
  let sb := B.sqrtNonneg b
  let d1 := B.add sm (B.mul sa sb)
  let d2 := B.add (B.add (B.sqrtNonneg (B.add (B.add a b) (B.mul B.two sm))) sa) sb
  B.div B.one (B.mul d1 d2)

/-- `G'(p)` at a point `p ∈ [0, 1)` (uses nonsingular `ψ`-expansion on `[0, 1/16]`). -/
def GDerivPt (p : B) : B :=
  if B.exactEq p B.zero then fourL
  else if B.le p (B.ofRat 1 16) then
    let t := B.sqrtNonneg p
    let (psi0, psi1, _) := psiJet t
    B.sub fourL (B.div (B.mul t (B.add (B.mul B.three psi0) (B.mul t psi1))) B.two)
  else
    (GJet p).2.1

/-- Certified enclosure of strictly decreasing `G'(p)` on `[p_lo, p_hi] ⊆ [0, 1)`. -/
def GDerivSafe (pLo pHi : B) : B :=
  B.hull (GDerivPt pHi) (GDerivPt pLo)

/-- Certified enclosure of concave `G(p)` on `[p_lo, p_hi] ⊆ [0, 1]`. -/
def GValEncl (pLo pHi : B) : B :=
  if band (B.exactEq pLo B.one) (B.exactEq pHi B.one) then B.zero
  else if B.lt pLo B.one then
    let ga := GArb pLo
    let gb := GArb pHi
    let glo := B.min ga gb
    let gpLo := GDerivPt pLo
    let ghi :=
      if B.nonpos gpLo then ga
      else if B.lt pHi B.one then
        let gpHi := GDerivPt pHi
        if B.nonneg gpHi then gb
        else if band (B.pos gpLo) (B.negPred gpHi) then
          let num := B.add (B.sub (B.mul gpLo gb) (B.mul gpHi ga))
                        (B.mul (B.mul gpLo (B.neg gpHi)) (B.sub pHi pLo))
          B.div num (B.sub gpLo gpHi)
        else
          B.add ga (B.mul (B.max B.zero gpLo) (B.sub pHi pLo))
      else
        B.add ga (B.mul (B.max B.zero gpLo) (B.sub pHi pLo))
    B.interOpt (B.hull glo ghi) (GArb (B.hull pLo pHi))
  else
    ⟨0, 0, false⟩

/-- `f_sh(p) = p - G(p) / (4 L)` (strictly increasing on `[0, 1]`). -/
def fSh (p : B) : B :=
  B.sub p (B.div (GArb p) fourL)

/-- Certified enclosure of `(p₁ - G(p₁)/(4L)) - (p₀ - G(p₀)/(4L))` on `[p0Lo, p0Hi] × [p1Lo, p1Hi]`. -/
def shEnclNonneg (p0Lo p0Hi p1Lo p1Hi : B) : B :=
  B.hull (B.sub (fSh p1Lo) (fSh p0Hi)) (B.sub (fSh p1Hi) (fSh p0Lo))

/-- Certified lower-bound ball for quadratic `q₀ + q₁ x + q₂ x²` over `x ∈ [xLo, xHi]`. -/
def quadMinInterval (q0 q1 q2 xLo xHi : B) : B :=
  let vLo := B.add q0 (B.mul xLo (B.add q1 (B.mul q2 xLo)))
  let vHi := B.add q0 (B.mul xHi (B.add q1 (B.mul q2 xHi)))
  let best := B.min vLo vHi
  if B.pos q2 then
    let xv := B.div (B.neg q1) (B.mul B.two q2)
    if bor (B.lt xv xLo) (B.lt xHi xv) then best
    else B.min best (B.sub q0 (B.div (B.sq q1) (B.mul B.four q2)))
  else if B.nonpos q2 then
    best
  else
    let xIv := B.hull xLo xHi
    let vIv := B.add q0 (B.mul xIv (B.add q1 (B.mul q2 xIv)))
    B.min best vIv

/-- Precomputed corner-constant enclosures on `t ∈ [0, T_max]`. -/
structure CornerConsts where
  w0Lo   : B
  w0Hi   : B
  phi1Hi : B
  psiHi  : B
  cgHi   : B
  cqLo   : B
  deriving Repr, DecidableEq

/-- Loop helper for `precomputeCornerConsts` across `k = 0 .. nSub - 1`. -/
def precomputeCornerLoop (tMax : B) (nSub : Nat) : Nat → CornerConsts → CornerConsts
  | 0, acc => acc
  | k + 1, acc =>
    let bN := B.ofInt (Int.ofNat nSub)
    let tk := B.hull
      (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
      (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
    let (pj0, pj1, pj2) := psiJet tk
    let w0 := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                      (B.mul (B.sq tk) pj2)) B.four
    let phi1 := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
    let sq := B.sqrt (B.sub B.one (B.sq tk))
    let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0) B.four)
    let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
    precomputeCornerLoop tMax nSub k
      { w0Lo   := B.min acc.w0Lo w0
        w0Hi   := B.max acc.w0Hi w0
        phi1Hi := B.max acc.phi1Hi phi1
        psiHi  := B.max acc.psiHi pj0
        cgHi   := B.max acc.cgHi cg
        cqLo   := B.min acc.cqLo cq }

/-- Certified bounds on `t ∈ [0, tMax]` partitioned into `nSub` uniform subintervals. -/
def precomputeCornerConsts (tMax : B) (nSub : Nat := 8) : CornerConsts :=
  precomputeCornerLoop tMax nSub nSub
    { w0Lo   := B.ofInt 100
      w0Hi   := B.ofInt (-100)
      phi1Hi := B.zero
      psiHi  := B.ofInt (-100)
      cgHi   := B.zero
      cqLo   := B.ofInt 100 }

end YuHalf.Cert.KernelEval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.JetSound`: Pointwise & Interval Soundness of `Jet2` and `Jet4`

Defines `HasJet2At` and `HasJet4At` using explicit `HasDerivAt` chains on neighborhoods of a real
point `x : ℝ` together with `Bmem` enclosures of the normalized Taylor coefficients `f^(k)(x) / k!`.

Because `Bmem` is pointwise compositional (`Bmem p x` holds for every real `x` in an interval ball
`p = B.hull pa pb`), applying the compositional rules at an arbitrary `x ∈ [pa.lbOf, pb.ubOf]`
simultaneously certifies uniform enclosures of `f(x), f'(x), ..., f^(4)(x)` across the entire interval!
-/

namespace YuHalf.Cert

/-! ## Order-2 Normalized Taylor Jet Soundness (`[f(x), f'(x), f''(x)/2]`) -/

/-- `HasJet2At f f₁ f₂ x j` certifies that `f` is twice differentiable at `x` with first derivative `f₁`
near `x` and second derivative `f₂ x` at `x`, and that `j` encloses `[f(x), f₁(x), f₂(x)/2]`. -/
structure HasJet2At (f f₁ f₂ : ℝ → ℝ) (x : ℝ) (j : Jet2) : Prop where
  deriv1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y
  deriv2 : HasDerivAt f₁ (f₂ x) x
  mem0   : Bmem j.c0 (f x)
  mem1   : Bmem j.c1 (f₁ x)
  mem2   : Bmem j.c2 (f₂ x / 2)

namespace HasJet2At

theorem const {c : B} {v : ℝ} (hv : Bmem c v) (x : ℝ) :
    HasJet2At (fun _ => v) (fun _ => 0) (fun _ => 0) x (Jet2.const c) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_const y v,
    hasDerivAt_const x 0, hv, Bmem_zero, ?_⟩
  rw [zero_div]; exact Bmem_zero

theorem var {p : B} {x : ℝ} (hx : Bmem p x) :
    HasJet2At (fun y => y) (fun _ => 1) (fun _ => 0) x (Jet2.var p) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_id y,
    hasDerivAt_const x 1, hx, Bmem_one, ?_⟩
  rw [zero_div]; exact Bmem_zero

theorem add {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) :
    HasJet2At (fun y => f y + g y) (fun y => f₁ y + g₁ y) (fun y => f₂ y + g₂ y)
      x (Jet2.add ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.add hy.2,
    ha.deriv2.add hb.deriv2, Bmem_add ha.mem0 hb.mem0, Bmem_add ha.mem1 hb.mem1, ?_⟩
  rw [add_div]
  exact Bmem_add ha.mem2 hb.mem2

theorem neg {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) :
    HasJet2At (fun y => -f y) (fun y => -f₁ y) (fun y => -f₂ y) x (Jet2.neg ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.neg,
    ha.deriv2.neg, Bmem_neg ha.mem0, Bmem_neg ha.mem1, ?_⟩
  rw [neg_div]
  exact Bmem_neg ha.mem2

theorem sub {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) :
    HasJet2At (fun y => f y - g y) (fun y => f₁ y - g₁ y) (fun y => f₂ y - g₂ y)
      x (Jet2.sub ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.sub hy.2,
    ha.deriv2.sub hb.deriv2, Bmem_sub ha.mem0 hb.mem0, Bmem_sub ha.mem1 hb.mem1, ?_⟩
  rw [sub_div]
  exact Bmem_sub ha.mem2 hb.mem2

theorem scale {s : B} {sv : ℝ} {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : HasJet2At f f₁ f₂ x ja) :
    HasJet2At (fun y => sv * f y) (fun y => sv * f₁ y) (fun y => sv * f₂ y)
      x (Jet2.scale s ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.const_mul sv,
    ha.deriv2.const_mul sv, Bmem_mul hs ha.mem0, Bmem_mul hs ha.mem1, ?_⟩
  rw [mul_div_assoc]
  exact Bmem_mul hs ha.mem2

theorem addConst {s : B} {sv : ℝ} {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : HasJet2At f f₁ f₂ x ja) :
    HasJet2At (fun y => sv + f y) f₁ f₂ x (Jet2.addConst s ja) := by
  unfold Jet2.addConst
  refine ⟨ha.deriv1.mono fun y hy => by simpa using hy,
    ha.deriv2, Bmem_add hs ha.mem0, ha.mem1, ha.mem2⟩

private theorem hasDerivAt_div_step {N D : ℝ → ℝ} {N' D' y : ℝ}
    (hN : HasDerivAt N N' y) (hD : HasDerivAt D D' y) (hy : D y ≠ 0) :
    HasDerivAt (fun z => N z / D z) ((N' - (N y / D y) * D') / D y) y :=
  (hN.fun_div hD hy).congr_deriv (by field_simp)

theorem mul {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) :
    HasJet2At (fun y => f y * g y)
      (fun y => f y * g₁ y + f₁ y * g y)
      (fun y => f y * g₂ y + 2 * (f₁ y * g₁ y) + f₂ y * g y)
      x (Jet2.mul ja jb) := by
  unfold Jet2.mul
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y ⟨hyf, hyg⟩ =>
      (hyf.fun_mul hyg).congr_deriv (by ring),
    ((hf_x.fun_mul hb.deriv2).fun_add (ha.deriv2.fun_mul hg_x)).congr_deriv (by ring),
    Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem0 hb.mem1) (Bmem_mul ha.mem1 hb.mem0),
    ?_⟩
  have he : (f x * g₂ x + 2 * (f₁ x * g₁ x) + f₂ x * g x) / 2 =
      (f x * (g₂ x / 2) + f₁ x * g₁ x) + (f₂ x / 2) * g x := by ring
  rw [he]
  exact Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem2) (Bmem_mul ha.mem1 hb.mem1))
    (Bmem_mul ha.mem2 hb.mem0)

private theorem mkJet2_of_mem {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {c0 c1 c2 : B} {j : Jet2}
    (hd1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y)
    (hd2 : HasDerivAt f₁ (f₂ x) x)
    (hm0 : Bmem c0 (f x))
    (hm1 : Bmem c1 (f₁ x))
    (hm2 : Bmem c2 (f₂ x / 2))
    (hj : j = Jet2.mk c0 c1 c2) :
    HasJet2At f f₁ f₂ x j := by
  subst hj
  exact ⟨hd1, hd2, hm0, hm1, hm2⟩

theorem div {f f₁ f₂ g g₁ g₂ : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hb : HasJet2At g g₁ g₂ x jb) (hg : g x ≠ 0) :
    let q := fun y => f y / g y
    let q₁ := fun y => (f₁ y - q y * g₁ y) / g y
    let q₂ := fun y => (f₂ y - q y * g₂ y - 2 * q₁ y * g₁ y) / g y
    HasJet2At q q₁ q₂ x (Jet2.div ja jb) := by
  intro q q₁ q₂
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  have hg_ev : ∀ᶠ y in nhds x, g y ≠ 0 := hg_x.continuousAt.eventually_ne hg
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt q (q₁ y) y :=
    (ha.deriv1.and (hb.deriv1.and hg_ev)).mono fun y ⟨hyf, hyg, hgy⟩ =>
      hasDerivAt_div_step hyf hyg hgy
  have hq_x : HasDerivAt q (q₁ x) x := hd1.self_of_nhds
  have hd2 : HasDerivAt q₁ (q₂ x) x :=
    (hasDerivAt_div_step (ha.deriv2.fun_sub (hq_x.fun_mul hb.deriv2)) hg_x hg).congr_deriv
      (by simp only [q₁, q₂]; ring)
  have hm0 := Bmem_div ha.mem0 hb.mem0
  have hm1 := Bmem_div (Bmem_sub ha.mem1 (Bmem_mul hm0 hb.mem1)) hb.mem0
  have hm2 := Bmem_div (Bmem_sub (Bmem_sub ha.mem2 (Bmem_mul hm0 hb.mem2)) (Bmem_mul hm1 hb.mem1))
    hb.mem0
  rw [show ((f₂ x / 2 - q x * (g₂ x / 2)) - q₁ x * g₁ x) / g x = q₂ x / 2 by
    simp only [q₂]; ring] at hm2
  exact mkJet2_of_mem hd1 hd2 hm0 hm1 hm2 rfl

theorem sqrt {f f₁ f₂ : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : HasJet2At f f₁ f₂ x ja) (hf : 0 < f x) :
    let s := fun y => Real.sqrt (f y)
    let s₁ := fun y => f₁ y / (2 * s y)
    let s₂ := fun y => (f₂ y - 2 * (s₁ y) ^ 2) / (2 * s y)
    HasJet2At s s₁ s₂ x (Jet2.sqrt ja) := by
  intro s s₁ s₂
  dsimp only [Jet2.sqrt]
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hf_ev : ∀ᶠ y in nhds x, 0 < f y := hf_x.continuousAt.eventually (lt_mem_nhds hf)
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt s (s₁ y) y :=
    (ha.deriv1.and hf_ev).mono fun y ⟨hyf, hfy⟩ => hyf.sqrt hfy.ne'
  have hs_x : HasDerivAt s (s₁ x) x := hd1.self_of_nhds
  have h2s_ne : 2 * s x ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hf).ne'
  have hd2 : HasDerivAt s₁ (s₂ x) x :=
    (hasDerivAt_div_step ha.deriv2 (hs_x.const_mul 2) h2s_ne).congr_deriv
      (by simp only [s₁, s₂]; ring)
  have hm0 : Bmem _ (s x) := Bmem_sqrt ha.mem0
  have h2m0 : Bmem _ (2 * s x) := Bmem_mul Bmem_two hm0
  have hm1 : Bmem _ (s₁ x) := Bmem_div ha.mem1 h2m0
  refine ⟨hd1, hd2, hm0, hm1, ?_⟩
  have he : s₂ x / 2 = (f₂ x / 2 - s₁ x * s₁ x) / (2 * s x) := by
    simp only [s₂]; ring
  rw [he]
  exact Bmem_div (Bmem_sub ha.mem2 (Bmem_mul hm1 hm1)) h2m0

end HasJet2At

/-! ## Order-4 Normalized Taylor Jet Soundness (`[f, f', f''/2, f'''/6, f''''/24]`) -/

/-- `HasJet4At f f₁ f₂ f₃ f₄ x j` certifies a 4th-order `HasDerivAt` chain at `x` together with `Bmem`
enclosures of `[f(x), f₁(x), f₂(x)/2, f₃(x)/6, f₄(x)/24]`. -/
structure HasJet4At (f f₁ f₂ f₃ f₄ : ℝ → ℝ) (x : ℝ) (j : Jet4) : Prop where
  deriv1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y
  deriv2 : ∀ᶠ y in nhds x, HasDerivAt f₁ (f₂ y) y
  deriv3 : ∀ᶠ y in nhds x, HasDerivAt f₂ (f₃ y) y
  deriv4 : HasDerivAt f₃ (f₄ x) x
  mem0   : Bmem j.c0 (f x)
  mem1   : Bmem j.c1 (f₁ x)
  mem2   : Bmem j.c2 (f₂ x / 2)
  mem3   : Bmem j.c3 (f₃ x / 6)
  mem4   : Bmem j.c4 (f₄ x / 24)

namespace HasJet4At

theorem const {c : B} {v : ℝ} (hv : Bmem c v) (x : ℝ) :
    HasJet4At (fun _ => v) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      x (Jet4.const c) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_const y v,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 0,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 0,
    hasDerivAt_const x 0, hv, Bmem_zero, ?_, ?_, ?_⟩ <;> (rw [zero_div]; exact Bmem_zero)

theorem var {p : B} {x : ℝ} (hx : Bmem p x) :
    HasJet4At (fun y => y) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      x (Jet4.var p) := by
  refine ⟨Filter.Eventually.of_forall fun y => hasDerivAt_id y,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 1,
    Filter.Eventually.of_forall fun y => hasDerivAt_const y 0,
    hasDerivAt_const x 0, hx, Bmem_one, ?_, ?_, ?_⟩ <;> (rw [zero_div]; exact Bmem_zero)

theorem add {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) :
    HasJet4At (fun y => f y + g y) (fun y => f₁ y + g₁ y) (fun y => f₂ y + g₂ y)
      (fun y => f₃ y + g₃ y) (fun y => f₄ y + g₄ y) x (Jet4.add ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.add hy.2,
    (ha.deriv2.and hb.deriv2).mono fun y hy => hy.1.add hy.2,
    (ha.deriv3.and hb.deriv3).mono fun y hy => hy.1.add hy.2,
    ha.deriv4.add hb.deriv4,
    Bmem_add ha.mem0 hb.mem0, Bmem_add ha.mem1 hb.mem1, ?_, ?_, ?_⟩ <;>
  · rw [add_div]; first | exact Bmem_add ha.mem2 hb.mem2 | exact Bmem_add ha.mem3 hb.mem3 | exact Bmem_add ha.mem4 hb.mem4

theorem neg {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) :
    HasJet4At (fun y => -f y) (fun y => -f₁ y) (fun y => -f₂ y)
      (fun y => -f₃ y) (fun y => -f₄ y) x (Jet4.neg ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.neg,
    ha.deriv2.mono fun y hy => hy.neg,
    ha.deriv3.mono fun y hy => hy.neg,
    ha.deriv4.neg,
    Bmem_neg ha.mem0, Bmem_neg ha.mem1, ?_, ?_, ?_⟩ <;>
  · rw [neg_div]; first | exact Bmem_neg ha.mem2 | exact Bmem_neg ha.mem3 | exact Bmem_neg ha.mem4

theorem sub {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) :
    HasJet4At (fun y => f y - g y) (fun y => f₁ y - g₁ y) (fun y => f₂ y - g₂ y)
      (fun y => f₃ y - g₃ y) (fun y => f₄ y - g₄ y) x (Jet4.sub ja jb) := by
  refine ⟨(ha.deriv1.and hb.deriv1).mono fun y hy => hy.1.sub hy.2,
    (ha.deriv2.and hb.deriv2).mono fun y hy => hy.1.sub hy.2,
    (ha.deriv3.and hb.deriv3).mono fun y hy => hy.1.sub hy.2,
    ha.deriv4.sub hb.deriv4,
    Bmem_sub ha.mem0 hb.mem0, Bmem_sub ha.mem1 hb.mem1, ?_, ?_, ?_⟩ <;>
  · rw [sub_div]; first | exact Bmem_sub ha.mem2 hb.mem2 | exact Bmem_sub ha.mem3 hb.mem3 | exact Bmem_sub ha.mem4 hb.mem4

theorem scale {s : B} {sv : ℝ} {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) :
    HasJet4At (fun y => sv * f y) (fun y => sv * f₁ y) (fun y => sv * f₂ y)
      (fun y => sv * f₃ y) (fun y => sv * f₄ y) x (Jet4.scale s ja) := by
  refine ⟨ha.deriv1.mono fun y hy => hy.const_mul sv,
    ha.deriv2.mono fun y hy => hy.const_mul sv,
    ha.deriv3.mono fun y hy => hy.const_mul sv,
    ha.deriv4.const_mul sv,
    Bmem_mul hs ha.mem0, Bmem_mul hs ha.mem1, ?_, ?_, ?_⟩ <;>
  · rw [mul_div_assoc]; first | exact Bmem_mul hs ha.mem2 | exact Bmem_mul hs ha.mem3 | exact Bmem_mul hs ha.mem4

theorem addConst {s : B} {sv : ℝ} {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) :
    HasJet4At (fun y => sv + f y) f₁ f₂ f₃ f₄ x (Jet4.addConst s ja) := by
  unfold Jet4.addConst
  refine ⟨ha.deriv1.mono fun y hy => by simpa using hy,
    ha.deriv2, ha.deriv3, ha.deriv4,
    Bmem_add hs ha.mem0, ha.mem1, ha.mem2, ha.mem3, ha.mem4⟩

theorem mul {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) :
    HasJet4At (fun y => f y * g y)
      (fun y => f y * g₁ y + f₁ y * g y)
      (fun y => f y * g₂ y + 2 * f₁ y * g₁ y + f₂ y * g y)
      (fun y => f y * g₃ y + 3 * f₁ y * g₂ y + 3 * f₂ y * g₁ y + f₃ y * g y)
      (fun y => f y * g₄ y + 4 * f₁ y * g₃ y + 6 * f₂ y * g₂ y + 4 * f₃ y * g₁ y + f₄ y * g y)
      x (Jet4.mul ja jb) := by
  unfold Jet4.mul
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hf1_x : HasDerivAt f₁ (f₂ x) x := ha.deriv2.self_of_nhds
  have hf2_x : HasDerivAt f₂ (f₃ x) x := ha.deriv3.self_of_nhds
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  have hg1_x : HasDerivAt g₁ (g₂ x) x := hb.deriv2.self_of_nhds
  have hg2_x : HasDerivAt g₂ (g₃ x) x := hb.deriv3.self_of_nhds
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt (fun z => f z * g z) (f y * g₁ y + f₁ y * g y) y :=
    (ha.deriv1.and hb.deriv1).mono fun y ⟨hyf, hyg⟩ => (hyf.fun_mul hyg).congr_deriv (by ring)
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt (fun z => f z * g₁ z + f₁ z * g z)
      (f y * g₂ y + 2 * f₁ y * g₁ y + f₂ y * g y) y :=
    (ha.deriv1.and (ha.deriv2.and (hb.deriv1.and hb.deriv2))).mono
      fun y ⟨hf0, hf1, hg0, hg1⟩ =>
        ((hf0.fun_mul hg1).fun_add (hf1.fun_mul hg0)).congr_deriv (by ring)
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt (fun z => f z * g₂ z + 2 * f₁ z * g₁ z + f₂ z * g z)
      (f y * g₃ y + 3 * f₁ y * g₂ y + 3 * f₂ y * g₁ y + f₃ y * g y) y :=
    (ha.deriv1.and (ha.deriv2.and (ha.deriv3.and
      (hb.deriv1.and (hb.deriv2.and hb.deriv3))))).mono
      fun y ⟨hf0, hf1, hf2, hg0, hg1, hg2⟩ =>
        (((hf0.fun_mul hg2).fun_add ((hf1.const_mul 2).fun_mul hg1)).fun_add
          (hf2.fun_mul hg0)).congr_deriv (by ring)
  have hd4 : HasDerivAt
      (fun z => f z * g₃ z + 3 * f₁ z * g₂ z + 3 * f₂ z * g₁ z + f₃ z * g z)
      (f x * g₄ x + 4 * f₁ x * g₃ x + 6 * f₂ x * g₂ x + 4 * f₃ x * g₁ x + f₄ x * g x) x :=
    ((((hf_x.fun_mul hb.deriv4).fun_add ((hf1_x.const_mul 3).fun_mul hg2_x)).fun_add
      ((hf2_x.const_mul 3).fun_mul hg1_x)).fun_add (ha.deriv4.fun_mul hg_x)).congr_deriv (by ring)
  refine ⟨hd1, hd2, hd3, hd4,
    Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem0 hb.mem1) (Bmem_mul ha.mem1 hb.mem0),
    ?_, ?_, ?_⟩
  · have he : (f x * g₂ x + 2 * f₁ x * g₁ x + f₂ x * g x) / 2 =
        (f x * (g₂ x / 2) + f₁ x * g₁ x) + (f₂ x / 2) * g x := by ring
    rw [he]
    exact Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem2) (Bmem_mul ha.mem1 hb.mem1))
      (Bmem_mul ha.mem2 hb.mem0)
  · have he : (f x * g₃ x + 3 * f₁ x * g₂ x + 3 * f₂ x * g₁ x + f₃ x * g x) / 6 =
        ((f x * (g₃ x / 6) + f₁ x * (g₂ x / 2)) + (f₂ x / 2) * g₁ x) + (f₃ x / 6) * g x := by ring
    rw [he]
    exact Bmem_add
      (Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem3) (Bmem_mul ha.mem1 hb.mem2))
        (Bmem_mul ha.mem2 hb.mem1))
      (Bmem_mul ha.mem3 hb.mem0)
  · have he : (f x * g₄ x + 4 * f₁ x * g₃ x + 6 * f₂ x * g₂ x + 4 * f₃ x * g₁ x + f₄ x * g x) / 24 =
        (((f x * (g₄ x / 24) + f₁ x * (g₃ x / 6)) + (f₂ x / 2) * (g₂ x / 2)) +
          (f₃ x / 6) * g₁ x) + (f₄ x / 24) * g x := by ring
    rw [he]
    exact Bmem_add
      (Bmem_add
        (Bmem_add (Bmem_add (Bmem_mul ha.mem0 hb.mem4) (Bmem_mul ha.mem1 hb.mem3))
          (Bmem_mul ha.mem2 hb.mem2))
        (Bmem_mul ha.mem3 hb.mem1))
      (Bmem_mul ha.mem4 hb.mem0)

private theorem mkJet4_of_mem {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {c0 c1 c2 c3 c4 : B} {j : Jet4}
    (hd1 : ∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y)
    (hd2 : ∀ᶠ y in nhds x, HasDerivAt f₁ (f₂ y) y)
    (hd3 : ∀ᶠ y in nhds x, HasDerivAt f₂ (f₃ y) y)
    (hd4 : HasDerivAt f₃ (f₄ x) x)
    (hm0 : Bmem c0 (f x))
    (hm1 : Bmem c1 (f₁ x))
    (hm2 : Bmem c2 (f₂ x / 2))
    (hm3 : Bmem c3 (f₃ x / 6))
    (hm4 : Bmem c4 (f₄ x / 24))
    (hj : j = Jet4.mk c0 c1 c2 c3 c4) :
    HasJet4At f f₁ f₂ f₃ f₄ x j := by
  subst hj
  exact ⟨hd1, hd2, hd3, hd4, hm0, hm1, hm2, hm3, hm4⟩

theorem div {f f₁ f₂ f₃ f₄ g g₁ g₂ g₃ g₄ : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hb : HasJet4At g g₁ g₂ g₃ g₄ x jb) (hg : g x ≠ 0) :
    let q := fun y => f y / g y
    let q₁ := fun y => (f₁ y - q y * g₁ y) / g y
    let q₂ := fun y => (f₂ y - q y * g₂ y - 2 * q₁ y * g₁ y) / g y
    let q₃ := fun y => (f₃ y - q y * g₃ y - 3 * q₁ y * g₂ y - 3 * q₂ y * g₁ y) / g y
    let q₄ := fun y =>
      (f₄ y - q y * g₄ y - 4 * q₁ y * g₃ y - 6 * q₂ y * g₂ y - 4 * q₃ y * g₁ y) / g y
    HasJet4At q q₁ q₂ q₃ q₄ x (Jet4.div ja jb) := by
  intro q q₁ q₂ q₃ q₄
  have hg_x : HasDerivAt g (g₁ x) x := hb.deriv1.self_of_nhds
  have hg1_x : HasDerivAt g₁ (g₂ x) x := hb.deriv2.self_of_nhds
  have hg2_x : HasDerivAt g₂ (g₃ x) x := hb.deriv3.self_of_nhds
  have hg_ev : ∀ᶠ y in nhds x, g y ≠ 0 := hg_x.continuousAt.eventually_ne hg
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt q (q₁ y) y :=
    (ha.deriv1.and (hb.deriv1.and hg_ev)).mono fun y ⟨hyf, hyg, hgy⟩ =>
      HasJet2At.hasDerivAt_div_step hyf hyg hgy
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt q₁ (q₂ y) y :=
    (ha.deriv2.and (hd1.and (hb.deriv1.and (hb.deriv2.and hg_ev)))).mono
      fun y ⟨hf1, hq0, hg0, hg1, hgy⟩ =>
        (HasJet2At.hasDerivAt_div_step (hf1.fun_sub (hq0.fun_mul hg1)) hg0 hgy).congr_deriv
          (by simp only [q₁, q₂]; ring)
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt q₂ (q₃ y) y :=
    (ha.deriv3.and (hd1.and (hd2.and (hb.deriv1.and (hb.deriv2.and (hb.deriv3.and hg_ev)))))).mono
      fun y ⟨hf2, hq0, hq1, hg0, hg1, hg2, hgy⟩ =>
        (HasJet2At.hasDerivAt_div_step
          ((hf2.fun_sub (hq0.fun_mul hg2)).fun_sub ((hq1.const_mul 2).fun_mul hg1))
          hg0 hgy).congr_deriv (by simp only [q₂, q₃]; ring)
  have hq0_x : HasDerivAt q (q₁ x) x := hd1.self_of_nhds
  have hq1_x : HasDerivAt q₁ (q₂ x) x := hd2.self_of_nhds
  have hq2_x : HasDerivAt q₂ (q₃ x) x := hd3.self_of_nhds
  have hd4 : HasDerivAt q₃ (q₄ x) x :=
    (HasJet2At.hasDerivAt_div_step
      (((ha.deriv4.fun_sub (hq0_x.fun_mul hb.deriv4)).fun_sub
        ((hq1_x.const_mul 3).fun_mul hg2_x)).fun_sub
        ((hq2_x.const_mul 3).fun_mul hg1_x))
      hg_x hg).congr_deriv (by simp only [q₃, q₄]; ring)
  have hm0 := Bmem_div ha.mem0 hb.mem0
  have hm1 := Bmem_div (Bmem_sub ha.mem1 (Bmem_mul hm0 hb.mem1)) hb.mem0
  have hm2 := Bmem_div (Bmem_sub (Bmem_sub ha.mem2 (Bmem_mul hm0 hb.mem2)) (Bmem_mul hm1 hb.mem1))
    hb.mem0
  rw [show ((f₂ x / 2 - q x * (g₂ x / 2)) - q₁ x * g₁ x) / g x = q₂ x / 2 by
    simp only [q₂]; ring] at hm2
  have hm3 := Bmem_div
    (Bmem_sub (Bmem_sub (Bmem_sub ha.mem3 (Bmem_mul hm0 hb.mem3)) (Bmem_mul hm1 hb.mem2))
      (Bmem_mul hm2 hb.mem1))
    hb.mem0
  rw [show (((f₃ x / 6 - q x * (g₃ x / 6)) - q₁ x * (g₂ x / 2)) - (q₂ x / 2) * g₁ x) / g x =
      q₃ x / 6 by simp only [q₃]; ring] at hm3
  have hm4 := Bmem_div
    (Bmem_sub
      (Bmem_sub (Bmem_sub (Bmem_sub ha.mem4 (Bmem_mul hm0 hb.mem4)) (Bmem_mul hm1 hb.mem3))
        (Bmem_mul hm2 hb.mem2))
      (Bmem_mul hm3 hb.mem1))
    hb.mem0
  rw [show ((((f₄ x / 24 - q x * (g₄ x / 24)) - q₁ x * (g₃ x / 6)) - (q₂ x / 2) * (g₂ x / 2)) -
      (q₃ x / 6) * g₁ x) / g x = q₄ x / 24 by simp only [q₄]; ring] at hm4
  exact mkJet4_of_mem hd1 hd2 hd3 hd4 hm0 hm1 hm2 hm3 hm4 rfl

theorem sqrt {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : HasJet4At f f₁ f₂ f₃ f₄ x ja) (hf : 0 < f x) :
    let s := fun y => Real.sqrt (f y)
    let s₁ := fun y => f₁ y / (2 * s y)
    let s₂ := fun y => (f₂ y - 2 * s₁ y * s₁ y) / (2 * s y)
    let s₃ := fun y => (f₃ y - 6 * s₁ y * s₂ y) / (2 * s y)
    let s₄ := fun y => (f₄ y - 8 * s₁ y * s₃ y - 6 * s₂ y * s₂ y) / (2 * s y)
    HasJet4At s s₁ s₂ s₃ s₄ x (Jet4.sqrt ja) := by
  intro s s₁ s₂ s₃ s₄
  have hf_x : HasDerivAt f (f₁ x) x := ha.deriv1.self_of_nhds
  have hf_ev : ∀ᶠ y in nhds x, 0 < f y := hf_x.continuousAt.eventually (lt_mem_nhds hf)
  have h2s_ev : ∀ᶠ y in nhds x, 2 * s y ≠ 0 :=
    hf_ev.mono fun y hfy => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hfy).ne'
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt s (s₁ y) y :=
    (ha.deriv1.and hf_ev).mono fun y ⟨hyf, hfy⟩ => hyf.sqrt hfy.ne'
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt s₁ (s₂ y) y :=
    (ha.deriv2.and (hd1.and h2s_ev)).mono fun y ⟨hf1, hs0, h2sy⟩ =>
      (HasJet2At.hasDerivAt_div_step hf1 (hs0.const_mul 2) h2sy).congr_deriv
        (by simp only [s₁, s₂]; ring)
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt s₂ (s₃ y) y :=
    (ha.deriv3.and (hd1.and (hd2.and h2s_ev))).mono fun y ⟨hf2, hs0, hs1, h2sy⟩ =>
      (HasJet2At.hasDerivAt_div_step
        (hf2.fun_sub ((hs1.const_mul 2).fun_mul hs1)) (hs0.const_mul 2) h2sy).congr_deriv
        (by simp only [s₂, s₃]; ring)
  have hs0_x : HasDerivAt s (s₁ x) x := hd1.self_of_nhds
  have hs1_x : HasDerivAt s₁ (s₂ x) x := hd2.self_of_nhds
  have hs2_x : HasDerivAt s₂ (s₃ x) x := hd3.self_of_nhds
  have h2s_x : 2 * s x ≠ 0 := h2s_ev.self_of_nhds
  have hd4 : HasDerivAt s₃ (s₄ x) x :=
    (HasJet2At.hasDerivAt_div_step
      (ha.deriv4.fun_sub ((hs1_x.const_mul 6).fun_mul hs2_x))
      (hs0_x.const_mul 2) h2s_x).congr_deriv (by simp only [s₃, s₄]; ring)
  have hm0 := Bmem_sqrt ha.mem0
  have h2m0 := Bmem_mul Bmem_two hm0
  have hm1 := Bmem_div ha.mem1 h2m0
  have hm2 := Bmem_div (Bmem_sub ha.mem2 (Bmem_mul hm1 hm1)) h2m0
  rw [show (f₂ x / 2 - s₁ x * s₁ x) / (2 * s x) = s₂ x / 2 by simp only [s₂]; ring] at hm2
  have hm3 := Bmem_div (Bmem_sub (Bmem_sub ha.mem3 (Bmem_mul hm1 hm2)) (Bmem_mul hm2 hm1)) h2m0
  rw [show ((f₃ x / 6 - s₁ x * (s₂ x / 2)) - (s₂ x / 2) * s₁ x) / (2 * s x) = s₃ x / 6 by
    simp only [s₃]; ring] at hm3
  have hm4 := Bmem_div
    (Bmem_sub (Bmem_sub (Bmem_sub ha.mem4 (Bmem_mul hm1 hm3)) (Bmem_mul hm2 hm2))
      (Bmem_mul hm3 hm1))
    h2m0
  rw [show (((f₄ x / 24 - s₁ x * (s₃ x / 6)) - (s₂ x / 2) * (s₂ x / 2)) - (s₃ x / 6) * s₁ x) /
      (2 * s x) = s₄ x / 24 by simp only [s₄]; ring] at hm4
  exact mkJet4_of_mem hd1 hd2 hd3 hd4 hm0 hm1 hm2 hm3 hm4 rfl

end HasJet4At

/-- Existential wrapper `∃ f₁ f₂, HasJet2At f f₁ f₂ x j` that composes without tracking symbolic `f₁, f₂`
and extracts canonical `deriv f` and `deriv (deriv f)` enclosures at `x`. -/
def ExistsJet2At (f : ℝ → ℝ) (x : ℝ) (j : Jet2) : Prop :=
  ∃ f₁ f₂, HasJet2At f f₁ f₂ x j

theorem ExistsJet2At.to_deriv {f : ℝ → ℝ} {x : ℝ} {j : Jet2} (h : ExistsJet2At f x j) :
    HasJet2At f (deriv f) (deriv (deriv f)) x j := by
  rcases h with ⟨f₁, f₂, hj⟩
  have heq1 : f₁ =ᶠ[nhds x] deriv f := hj.deriv1.mono fun y hy => hy.deriv.symm
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt f (deriv f y) y :=
    (hj.deriv1.and heq1).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd2 : HasDerivAt (deriv f) (f₂ x) x := hj.deriv2.congr_of_eventuallyEq heq1.symm
  have hx1 : f₁ x = deriv f x := heq1.eq_of_nhds
  have hx2 : f₂ x = deriv (deriv f) x := hd2.deriv.symm
  exact ⟨hd1, hx2 ▸ hd2, hj.mem0, hx1 ▸ hj.mem1, hx2 ▸ hj.mem2⟩

/-- Existential wrapper `∃ f₁ f₂ f₃ f₄, HasJet4At f f₁ f₂ f₃ f₄ x j` that extracts canonical
iterated `deriv` enclosures up to order 4 at `x`. -/
def ExistsJet4At (f : ℝ → ℝ) (x : ℝ) (j : Jet4) : Prop :=
  ∃ f₁ f₂ f₃ f₄, HasJet4At f f₁ f₂ f₃ f₄ x j

theorem ExistsJet4At.to_deriv {f : ℝ → ℝ} {x : ℝ} {j : Jet4} (h : ExistsJet4At f x j) :
    HasJet4At f (deriv f) (deriv^[2] f) (deriv^[3] f) (deriv^[4] f) x j := by
  rcases h with ⟨f₁, f₂, f₃, f₄, hj⟩
  have heq1 : f₁ =ᶠ[nhds x] deriv f := hj.deriv1.mono fun y hy => hy.deriv.symm
  have hd1 : ∀ᶠ y in nhds x, HasDerivAt f (deriv f y) y :=
    (hj.deriv1.and heq1).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd2_raw : ∀ᶠ y in nhds x, HasDerivAt (deriv f) (f₂ y) y :=
    (hj.deriv2.and heq1.eventuallyEq_nhds).mono fun y ⟨hy, he⟩ => hy.congr_of_eventuallyEq he.symm
  have heq2 : f₂ =ᶠ[nhds x] deriv^[2] f := hd2_raw.mono fun y hy => hy.deriv.symm
  have hd2 : ∀ᶠ y in nhds x, HasDerivAt (deriv f) (deriv^[2] f y) y :=
    (hd2_raw.and heq2).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd3_raw : ∀ᶠ y in nhds x, HasDerivAt (deriv^[2] f) (f₃ y) y :=
    (hj.deriv3.and heq2.eventuallyEq_nhds).mono fun y ⟨hy, he⟩ => hy.congr_of_eventuallyEq he.symm
  have heq3 : f₃ =ᶠ[nhds x] deriv^[3] f := hd3_raw.mono fun y hy => hy.deriv.symm
  have hd3 : ∀ᶠ y in nhds x, HasDerivAt (deriv^[2] f) (deriv^[3] f y) y :=
    (hd3_raw.and heq3).mono fun y ⟨hy, he⟩ => he ▸ hy
  have hd4_raw : HasDerivAt (deriv^[3] f) (f₄ x) x := hj.deriv4.congr_of_eventuallyEq heq3.symm
  have hx1 : f₁ x = deriv f x := heq1.eq_of_nhds
  have hx2 : f₂ x = deriv^[2] f x := heq2.eq_of_nhds
  have hx3 : f₃ x = deriv^[3] f x := heq3.eq_of_nhds
  have hx4 : f₄ x = deriv^[4] f x := hd4_raw.deriv.symm
  exact ⟨hd1, hd2, hd3, hx4 ▸ hd4_raw, hj.mem0, hx1 ▸ hj.mem1, hx2 ▸ hj.mem2, hx3 ▸ hj.mem3,
    hx4 ▸ hj.mem4⟩

end YuHalf.Cert


