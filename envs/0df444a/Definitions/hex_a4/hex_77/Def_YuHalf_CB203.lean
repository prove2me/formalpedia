-- Prove2me | Definitions.hex_a4.hex_77.Def_YuHalf_CB203
-- name    : YuHalf_CB203
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T02:20:27.770863+00:00
-- url     : https://prove2.me/theorems/a4776333-f5ca-5f1b-a861-495760591d7b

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

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.Data.Bool.Basic

import Mathlib.Data.Finset.Dedup

import Mathlib.Data.Finset.Empty

import Mathlib.Data.Finsupp.Order

import Mathlib.Data.Multiset.ZeroCons

import Mathlib.Logic.Function.Basic

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Tactic.GCongr

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Algebra.Ring.Parity

import Mathlib.CategoryTheory.Preadditive.Basic

import Mathlib.Data.Fintype.OfMap

import Mathlib.Data.Fintype.Option

import Mathlib.Data.Sigma.Basic

import Mathlib.Logic.Equiv.Defs

import Mathlib.Topology.Category.Profinite.Nobeling.Successor

import Mathlib.Data.Nat.Cast.Order.Ring

import Mathlib.Geometry.Manifold.PartitionOfUnity

import Mathlib.Data.Finset.Erase

import Mathlib.Order.Defs.LinearOrder

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Algebra.Category.CommBialgCat

import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.AddConstMap.Basic

import Mathlib.Algebra.Order.GroupWithZero.Canonical

import Mathlib.Computability.Primrec.Basic

import Mathlib.Data.PFunctor.Multivariate.M

import Mathlib.Data.Set.Basic

import Mathlib.Logic.Denumerable

import Mathlib.Order.SuccPred.Basic

import Mathlib.Data.Finset.Filter

import Mathlib.Data.Finset.Max

import Definitions.hex_83.hex_8f.Def_YuHalf_CB202

import Definitions.hex_00.hex_3e.Def_YuHalf_CB201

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
# Compression ((M) Lemma 7.2; blueprint A1)

For Boolean `f`, the compressions `S_i f = s_i f + x_i |d_i f|` make `f` monotone without increasing
`E Ψ(T_ρ f)` for even concave `Ψ`; for strictly concave `Ψ` and `0 < ρ < 1`, equality forces `f` to be a
reflection of its full compression. We need it for `Ψ = D` (and `ψ = D - 1`, which differs by a constant).

The contract below is the consequence used downstream (the end of (M) Lemma 7.2). The worker may state and
prove (a)-(c) of Lemma 7.2 as helper lemmas in this file.

## Proof outline (helpers in the namespace `QStab.Compression`)

* (a) `compress_of_true`, `compress_of_false`: `S_i f` is the max (at `x_i = 1`) / min (at `x_i = -1`)
  of the two restrictions; hence `isBoolean_compress`, `monoIn_compress_self`, `monoIn_compress`
  (monotonicity in `x_j`, `j ≠ i`, is preserved), and `E_compress` (via `secS_compress` and
  `E_secS : E (s_i u) = E u`).
* (b) `T_sgn_mul`: if `g` does not depend on `x_i` then `T_ρ (x_i g) = ρ x_i T_ρ g`, and `indepAt_T`:
  `T_ρ g` does not depend on `x_i`. Hence `T_decomp`: `T_ρ h = σ + ρ x_i δ` with `σ = T_ρ s_i h`,
  `δ = T_ρ d_i h`, and `E_comp_T_eq`: `E Ψ(T_ρ h) = E[(Ψ(σ + ρδ) + Ψ(σ - ρδ))/2]`. For `S_i f` the
  same holds with `δ♯ = T_ρ |d_i f|` (`secS_compress`, `secD_compress`), and `|δ| ≤ δ♯`
  (`abs_T_le_T_abs`), `σ ± ρδ♯ ∈ [-1, 1]` (`compress_bounds`). The two-point inequality
  `two_point_le` (concavity; evenness of `Ψ` is not needed) gives `E_T_compress_le`; the strict
  versions `abs_T_lt_T_abs`, `two_point_lt` give `E_T_compress_lt` when `d_i f` takes both values
  `±1` and `0 < ρ < 1`.
* (c) `compress_eq_or`: otherwise `S_i f ∈ {f, f ∘ R_i}`.
* Iteration over `Finset.univ.toList` (`compressList`): `monotone_of_monoIn` turns monotonicity in
  every coordinate into `Monotone`; in the equality case every step is an equality
  (`eq_reflect_of_E_T_compressList_eq`) and the reflections compose into one mask
  (`reflectMask_comp`). `compression_general` is the result for any `Ψ` concave on `[-1, 1]`
  (strictly concave for the equality case); `compression_main` is the case `Ψ = D`.
-/

namespace QStab

namespace Compression

open Finset

variable {ι : Type*}

/-! ## Reflections and Boolean facts -/

theorem reflectMask_false (x : ι → Bool) : reflectMask (fun _ => false) x = x := by
  funext j; simp [reflectMask]

theorem reflectMask_comp (m m' : ι → Bool) (x : ι → Bool) :
    reflectMask m (reflectMask m' x) = reflectMask (fun j => xor (m' j) (m j)) x := by
  funext j; simp [reflectMask]

theorem isBounded_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) : IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

theorem kfac_nonneg {ρ : ℝ} (h0 : -1 ≤ ρ) (h1 : ρ ≤ 1) (a b : Bool) : 0 ≤ kfac ρ a b := by
  unfold kfac; split_ifs <;> linarith

theorem kfac_pos {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) (a b : Bool) : 0 < kfac ρ a b := by
  unfold kfac; split_ifs <;> linarith

theorem kfac_add_kfac_not (ρ : ℝ) (a b : Bool) : kfac ρ a b + kfac ρ a (!b) = 1 := by
  cases a <;> cases b <;> simp [kfac] <;> ring

theorem kfac_mul_sgn (ρ : ℝ) (a b : Bool) :
    kfac ρ a b * sgn b + kfac ρ a (!b) * sgn (!b) = ρ * sgn a := by
  cases a <;> cases b <;> simp [kfac, sgn] <;> ring

section NoFintype

variable [DecidableEq ι]

/-! ## Reflection of a single coordinate -/

/-- The mask of the single coordinate `i`. -/
def unitMask (i : ι) : ι → Bool := fun j => decide (j = i)

/-- The reflection `R_i` of the single coordinate `i`. -/
def flipAt (i : ι) (x : ι → Bool) : ι → Bool := reflectMask (unitMask i) x

theorem flipAt_apply_self (i : ι) (x : ι → Bool) : flipAt i x i = !x i := by
  simp [flipAt, reflectMask, unitMask]

theorem flipAt_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : flipAt i x j = x j := by
  simp [flipAt, reflectMask, unitMask, h]

theorem flipAt_eq_update (i : ι) (x : ι → Bool) : flipAt i x = Function.update x i (!x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt_apply_self]
  · rw [flipAt_apply_of_ne h, Function.update_of_ne h]

theorem flipAt_flipAt (i : ι) (x : ι → Bool) : flipAt i (flipAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipAt_apply_self]
  · rw [flipAt_apply_of_ne h, flipAt_apply_of_ne h]

/-! ## Functions not depending on a coordinate -/

/-- `g` does not depend on the coordinate `i`. -/
def IndepAt (i : ι) (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x b, g (Function.update x i b) = g x

theorem IndepAt.flipAt_eq {i : ι} {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (x : ι → Bool) :
    g (flipAt i x) = g x := by
  rw [flipAt_eq_update]; exact hg x _

theorem indepAt_of_flipAt {i : ι} {g : (ι → Bool) → ℝ} (hg : ∀ x, g (flipAt i x) = g x) :
    IndepAt i g := by
  intro x b
  by_cases hb : b = x i
  · rw [hb, Function.update_eq_self]
  · have : b = !x i := by cases b <;> cases h : x i <;> simp_all
    rw [this, ← flipAt_eq_update, hg]

theorem secS_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    secS i f (Function.update x i b) = secS i f x := by
  simp [secS, Function.update_idem]

theorem secD_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    secD i f (Function.update x i b) = secD i f x := by
  simp [secD, Function.update_idem]

theorem indepAt_secS (i : ι) (f : (ι → Bool) → ℝ) : IndepAt i (secS i f) := secS_update i f

theorem indepAt_secD (i : ι) (f : (ι → Bool) → ℝ) : IndepAt i (secD i f) := secD_update i f

/-- `f = s_i f + x_i d_i f`. -/
theorem secS_add_secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i f x + sgn (x i) * secD i f x = f x := by
  unfold secS secD
  cases h : x i
  · have : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    rw [this]; simp only [sgn, Bool.false_eq_true, if_false]; ring
  · have : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    rw [this]; simp only [sgn, if_true]; ring

theorem secS_eq_flipAt (i : ι) (u : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i u x = (u x + u (flipAt i x)) / 2 := by
  unfold secS
  rw [flipAt_eq_update]
  cases h : x i
  · have : Function.update x i false = x := by rw [← h, Function.update_eq_self]
    simp only [Bool.not_false]
    rw [this]; ring
  · have : Function.update x i true = x := by rw [← h, Function.update_eq_self]
    simp only [Bool.not_true]
    rw [this]

/-! ## The compression `S_i f = s_i f + x_i |d_i f|` -/

theorem compress_update (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) (b : Bool) :
    compress i f (Function.update x i b) = secS i f x + sgn b * |secD i f x| := by
  simp [compress, secS_update, secD_update, Function.update_self]

theorem secS_compress (i : ι) (f : (ι → Bool) → ℝ) : secS i (compress i f) = secS i f := by
  funext x
  rw [secS, compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, if_false, if_true]
  ring

theorem secD_compress (i : ι) (f : (ι → Bool) → ℝ) :
    secD i (compress i f) = fun x => |secD i f x| := by
  funext x
  rw [secD, compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, if_false, if_true]
  ring

/-- At a point with `x_i = 1`, `S_i f` is the maximum of the two restrictions. -/
theorem compress_of_true (i : ι) (f : (ι → Bool) → ℝ) {x : ι → Bool} (hx : x i = true) :
    compress i f x = max (f (Function.update x i true)) (f (Function.update x i false)) := by
  unfold compress secS secD
  rw [hx]
  simp only [sgn, if_true, one_mul]
  rcases le_total (f (Function.update x i true)) (f (Function.update x i false)) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-- At a point with `x_i = -1`, `S_i f` is the minimum of the two restrictions. -/
theorem compress_of_false (i : ι) (f : (ι → Bool) → ℝ) {x : ι → Bool} (hx : x i = false) :
    compress i f x = min (f (Function.update x i true)) (f (Function.update x i false)) := by
  unfold compress secS secD
  rw [hx]
  simp only [sgn, Bool.false_eq_true, if_false, neg_one_mul]
  rcases le_total (f (Function.update x i true)) (f (Function.update x i false)) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- (M) Lemma 7.2 (a): `S_i f` is Boolean. -/
theorem isBoolean_compress {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) :
    IsBoolean (compress i f) := by
  intro x
  cases hx : x i
  · rw [compress_of_false i f hx]
    rcases min_choice (f (Function.update x i true)) (f (Function.update x i false)) with h | h <;>
      rw [h] <;> exact hf _
  · rw [compress_of_true i f hx]
    rcases max_choice (f (Function.update x i true)) (f (Function.update x i false)) with h | h <;>
      rw [h] <;> exact hf _

/-! ## Monotonicity in a coordinate -/

/-- `f` is nondecreasing in the coordinate `j`. -/
def MonoIn (j : ι) (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f (Function.update x j false) ≤ f (Function.update x j true)

/-- (M) Lemma 7.2 (a): `S_i f` is nondecreasing in `x_i`. -/
theorem monoIn_compress_self (i : ι) (f : (ι → Bool) → ℝ) : MonoIn i (compress i f) := by
  intro x
  rw [compress_update, compress_update]
  simp only [sgn, Bool.false_eq_true, if_false, if_true]
  linarith [abs_nonneg (secD i f x)]

/-- (M) Lemma 7.2 (a): `S_i` preserves monotonicity in `x_j` for `j ≠ i`. -/
theorem monoIn_compress {i j : ι} (hji : j ≠ i) {f : (ι → Bool) → ℝ} (hf : MonoIn j f) :
    MonoIn j (compress i f) := by
  intro x
  have h0 : (Function.update x j false) i = x i := Function.update_of_ne (Ne.symm hji) _ _
  have h1 : (Function.update x j true) i = x i := Function.update_of_ne (Ne.symm hji) _ _
  cases hx : x i
  · rw [compress_of_false i f (h0.trans hx), compress_of_false i f (h1.trans hx)]
    simp only [Function.update_comm hji]
    exact min_le_min (hf _) (hf _)
  · rw [compress_of_true i f (h0.trans hx), compress_of_true i f (h1.trans hx)]
    simp only [Function.update_comm hji]
    exact max_le_max (hf _) (hf _)

/-- For Boolean `f`, `d_i f ∈ {1, 0, -1}`. -/
theorem secD_mem {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι) (x : ι → Bool) :
    secD i f x = 1 ∨ secD i f x = 0 ∨ secD i f x = -1 := by
  unfold secD
  rcases hf (Function.update x i true) with h1 | h1 <;>
    rcases hf (Function.update x i false) with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- (M) Lemma 7.2 (c): if `d_i f` does not take both values `±1`, then `S_i f ∈ {f, f ∘ R_i}`. -/
theorem compress_eq_or {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (i : ι)
    (h : ¬ ((∃ y, secD i f y = 1) ∧ (∃ y, secD i f y = -1))) :
    (∀ x, compress i f x = f x) ∨ (∀ x, compress i f x = f (flipAt i x)) := by
  by_cases h1 : ∃ y, secD i f y = 1
  · left
    intro x
    have habs : |secD i f x| = secD i f x := by
      rcases secD_mem hf i x with h' | h' | h'
      · rw [h']; norm_num
      · rw [h']; norm_num
      · exact absurd ⟨h1, x, h'⟩ h
    rw [compress, habs, secS_add_secD]
  · right
    intro x
    have habs : |secD i f x| = -secD i f x := by
      rcases secD_mem hf i x with h' | h' | h'
      · exact absurd ⟨x, h'⟩ h1
      · rw [h']; norm_num
      · rw [h']; norm_num
    rw [compress, habs, ← secS_add_secD i f (flipAt i x), (indepAt_secS i f).flipAt_eq,
      (indepAt_secD i f).flipAt_eq, flipAt_apply_self]
    cases x i <;> simp [sgn]

/-! ## Iterated compression -/

/-- Compression along all coordinates of a list (the last one first). -/
noncomputable def compressList (l : List ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  l.foldr compress f

theorem compressList_nil (f : (ι → Bool) → ℝ) : compressList ([] : List ι) f = f := rfl

theorem compressList_cons (i : ι) (l : List ι) (f : (ι → Bool) → ℝ) :
    compressList (i :: l) f = compress i (compressList l f) := rfl

theorem isBoolean_compressList {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (l : List ι) :
    IsBoolean (compressList l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact isBoolean_compress ih i

theorem monoIn_compressList (f : (ι → Bool) → ℝ) (l : List ι) :
    ∀ j ∈ l, MonoIn j (compressList l f) := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons i l ih =>
    intro j hj
    rw [compressList_cons]
    by_cases hji : j = i
    · subst hji; exact monoIn_compress_self j _
    · exact monoIn_compress hji (ih j ((List.mem_cons.1 hj).resolve_left hji))

end NoFintype

variable [Fintype ι] [DecidableEq ι]

/-- A function nondecreasing in every coordinate is monotone for the product order. -/
theorem monotone_of_monoIn {g : (ι → Bool) → ℝ} (hg : ∀ j, MonoIn j g) : Monotone g := by
  intro x y hxy
  suffices H : ∀ s : Finset ι, ∀ z : ι → Bool, z ≤ y → (∀ j, j ∉ s → z j = y j) → g z ≤ g y from
    H Finset.univ x hxy (fun j hj => absurd (Finset.mem_univ j) hj)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ hz
    have : z = y := funext fun j => hz j (Finset.notMem_empty j)
    rw [this]
  | insert a s ha ih =>
    intro z hzy hz
    have h1 : g z ≤ g (Function.update z a (y a)) := by
      by_cases hza : z a = y a
      · rw [← hza, Function.update_eq_self]
      · have hlt : z a < y a := lt_of_le_of_ne (hzy a) hza
        obtain ⟨h0, h1⟩ := Bool.lt_iff.1 hlt
        rw [h1]
        calc g z = g (Function.update z a false) := by rw [← h0, Function.update_eq_self]
          _ ≤ g (Function.update z a true) := hg a z
    have h2 : g (Function.update z a (y a)) ≤ g y := by
      apply ih
      · intro j
        by_cases hj : j = a
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hzy j
      · intro j hj
        by_cases hja : j = a
        · subst hja; simp
        · rw [Function.update_of_ne hja]
          exact hz j (by simp [hja, hj])
    exact h1.trans h2

/-! ## Sums and expectations under `R_i` -/

theorem sum_comp_flipAt (i : ι) (F : (ι → Bool) → ℝ) : ∑ y, F (flipAt i y) = ∑ y, F y :=
  Fintype.sum_bijective (flipAt i) (Function.Involutive.bijective (flipAt_flipAt i)) _ _
    (fun _ => rfl)

theorem sum_eq_half_sum_add_flipAt (i : ι) (F : (ι → Bool) → ℝ) :
    ∑ y, F y = (1 / 2) * ∑ y, (F y + F (flipAt i y)) := by
  rw [Finset.sum_add_distrib, sum_comp_flipAt i F]; ring

/-- Averaging over `x_i` does not change the expectation. -/
theorem E_secS (i : ι) (u : (ι → Bool) → ℝ) : E (secS i u) = E u := by
  have h1 : secS i u = fun x => (1 / 2 : ℝ) * (u x + u (reflectMask (unitMask i) x)) := by
    funext x; rw [secS_eq_flipAt]; simp only [flipAt]; ring
  rw [h1, E_smul, E_add, E_comp_reflectMask]
  ring

/-- (M) Lemma 7.2 (a): `E S_i f = E f`. -/
theorem E_compress (i : ι) (f : (ι → Bool) → ℝ) : E (compress i f) = E f := by
  rw [← E_secS i (compress i f), secS_compress, E_secS]

theorem E_compressList (f : (ι → Bool) → ℝ) (l : List ι) : E (compressList l f) = E f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [compressList_cons, E_compress, ih]

/-! ## The noise operator and the coordinate `i` -/

theorem T_eq_half (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h x = (1 / 2) * ∑ y, ((∏ j, kfac ρ (x j) (y j)) * h y +
      (∏ j, kfac ρ (x j) (flipAt i y j)) * h (flipAt i y)) :=
  sum_eq_half_sum_add_flipAt i _

/-- The key identity: if `g` does not depend on `x_i`, then `T_ρ (x_i g) = ρ x_i T_ρ g`. -/
theorem T_sgn_mul (ρ : ℝ) (i : ι) {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (x : ι → Bool) :
    T ρ (fun y => sgn (y i) * g y) x = ρ * sgn (x i) * T ρ g x := by
  rw [T_eq_half ρ i, T_eq_half ρ i g, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hK : ∀ z : ι → Bool, ∏ j, kfac ρ (x j) (z j) =
      kfac ρ (x i) (z i) * ∏ j ∈ univ.erase i, kfac ρ (x j) (z j) := fun z =>
    (Finset.mul_prod_erase univ (fun j => kfac ρ (x j) (z j)) (mem_univ i)).symm
  have hP : ∏ j ∈ univ.erase i, kfac ρ (x j) (flipAt i y j) =
      ∏ j ∈ univ.erase i, kfac ρ (x j) (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flipAt_apply_of_ne (ne_of_mem_erase hj)]
  rw [hK y, hK (flipAt i y), hP, flipAt_apply_self, hg.flipAt_eq]
  linear_combination
    (1 / 2 * (∏ j ∈ univ.erase i, kfac ρ (x j) (y j)) * g y) * kfac_mul_sgn ρ (x i) (y i) -
    (1 / 2 * ρ * sgn (x i) * (∏ j ∈ univ.erase i, kfac ρ (x j) (y j)) * g y) *
      kfac_add_kfac_not ρ (x i) (y i)

/-- If `g` does not depend on `x_i`, neither does `T_ρ g`. -/
theorem indepAt_T {i : ι} {g : (ι → Bool) → ℝ} (hg : IndepAt i g) (ρ : ℝ) :
    IndepAt i (T ρ g) := by
  apply indepAt_of_flipAt
  intro x
  have h := T_comp_reflectMask ρ (unitMask i) g x
  have h2 : (fun y => g (reflectMask (unitMask i) y)) = g := funext fun y => hg.flipAt_eq y
  rw [h2] at h
  exact h.symm

/-- `T_ρ h = σ + ρ x_i δ` with `σ = T_ρ s_i h`, `δ = T_ρ d_i h`. -/
theorem T_decomp (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h x = T ρ (secS i h) x + ρ * sgn (x i) * T ρ (secD i h) x := by
  have e : h = fun y => secS i h y + sgn (y i) * secD i h y :=
    funext fun y => (secS_add_secD i h y).symm
  conv_lhs => rw [e]
  rw [T_add, T_sgn_mul ρ i (indepAt_secD i h)]

theorem T_update_true (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h (Function.update x i true) = T ρ (secS i h) x + ρ * T ρ (secD i h) x := by
  rw [T_decomp ρ i h, Function.update_self, indepAt_T (indepAt_secS i h) ρ x true,
    indepAt_T (indepAt_secD i h) ρ x true]
  simp only [sgn, if_true, mul_one]

theorem T_update_false (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ h (Function.update x i false) = T ρ (secS i h) x - ρ * T ρ (secD i h) x := by
  rw [T_decomp ρ i h, Function.update_self, indepAt_T (indepAt_secS i h) ρ x false,
    indepAt_T (indepAt_secD i h) ρ x false]
  simp only [sgn, Bool.false_eq_true, if_false]
  ring

/-- Averaging over `x_i`: `E Ψ(T_ρ h) = E[(Ψ(σ + ρδ) + Ψ(σ - ρδ))/2]`. -/
theorem E_comp_T_eq (Ψ : ℝ → ℝ) (ρ : ℝ) (i : ι) (h : (ι → Bool) → ℝ) :
    E (fun x => Ψ (T ρ h x)) = E (fun x => (Ψ (T ρ (secS i h) x + ρ * T ρ (secD i h) x) +
      Ψ (T ρ (secS i h) x - ρ * T ρ (secD i h) x)) / 2) := by
  refine (E_secS i (fun x => Ψ (T ρ h x))).symm.trans ?_
  congr 1
  funext x
  simp only [secS]
  rw [T_update_true, T_update_false]

/-- Positivity of the kernel: `|T_ρ g| ≤ T_ρ |g|` for `|ρ| ≤ 1`. -/
theorem abs_T_le_T_abs {ρ : ℝ} (h0 : -1 ≤ ρ) (h1 : ρ ≤ 1) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    |T ρ g x| ≤ T ρ (fun y => |g y|) x := by
  simp only [T]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro y _
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => kfac_nonneg h0 h1 _ _)]

/-- Strict positivity of the kernel: if `g` takes both values `1` and `-1` and `|ρ| < 1`, then
`|T_ρ g| < T_ρ |g|` everywhere. -/
theorem abs_T_lt_T_abs {ρ : ℝ} (h0 : -1 < ρ) (h1 : ρ < 1) {g : (ι → Bool) → ℝ}
    {y₁ y₂ : ι → Bool} (hy₁ : g y₁ = 1) (hy₂ : g y₂ = -1) (x : ι → Bool) :
    |T ρ g x| < T ρ (fun y => |g y|) x := by
  have hK : ∀ y : ι → Bool, 0 < ∏ j, kfac ρ (x j) (y j) := fun y =>
    Finset.prod_pos fun j _ => kfac_pos h0 h1 _ _
  rw [abs_lt]
  constructor
  · have : 0 < T ρ (fun y => |g y|) x + T ρ g x := by
      simp only [T]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · rw [← mul_add]; exact mul_nonneg (hK y).le (by linarith [neg_abs_le (g y)])
      · rw [← mul_add, hy₁]; norm_num; exact hK y₁
    linarith
  · have : 0 < T ρ (fun y => |g y|) x - T ρ g x := by
      simp only [T]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · rw [← mul_sub]; exact mul_nonneg (hK y).le (by linarith [le_abs_self (g y)])
      · rw [← mul_sub, hy₂]; norm_num; exact hK y₂
    linarith

/-! ## Concavity: the two-point inequality -/

/-- For `Ψ` concave on `[-1,1]`, `w ↦ Ψ(c + w) + Ψ(c - w)` is nonincreasing in `|w|` on
`[-(1 - |c|), 1 - |c|]`. -/
theorem two_point_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| ≤ w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) ≤ Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  rcases ((abs_nonneg w₁).trans hw).eq_or_lt with h0 | hpos
  · have h1 : w₁ = 0 := by linarith
    rw [h1, ← h0]
  · obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
    have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
    have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
    have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have i₁ := hΨ.2 hp hm ht0 ht1 (by ring)
    have i₂ := hΨ.2 hm hp ht0 ht1 (by ring)
    have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
      simp only [smul_eq_mul]; linear_combination htw
    have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
      simp only [smul_eq_mul]; linear_combination -htw
    rw [e₁] at i₁
    rw [e₂] at i₂
    simp only [smul_eq_mul] at i₁ i₂
    linarith

/-- Strict version of `two_point_le` for strictly concave `Ψ` and `|w₁| < w₂`. -/
theorem two_point_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {c w₁ w₂ : ℝ}
    (hw : |w₁| < w₂) (hp : c + w₂ ∈ Set.Icc (-1 : ℝ) 1) (hm : c - w₂ ∈ Set.Icc (-1 : ℝ) 1) :
    Ψ (c + w₂) + Ψ (c - w₂) < Ψ (c + w₁) + Ψ (c - w₁) := by
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  have hpos : 0 < w₂ := (abs_nonneg w₁).trans_lt hw
  obtain ⟨t, ht⟩ : ∃ t, t = (w₂ + w₁) / (2 * w₂) := ⟨_, rfl⟩
  have hw₂ : w₂ ≠ 0 := ne_of_gt hpos
  have htw : t * (2 * w₂) = w₂ + w₁ := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have ht1 : 0 < 1 - t := by rw [ht, sub_pos, div_lt_one (by linarith)]; linarith
  have hne : c + w₂ ≠ c - w₂ := by intro h; linarith
  have i₁ := hΨ.2 hp hm hne ht0 ht1 (by ring)
  have i₂ := hΨ.2 hm hp hne.symm ht0 ht1 (by ring)
  have e₁ : t • (c + w₂) + (1 - t) • (c - w₂) = c + w₁ := by
    simp only [smul_eq_mul]; linear_combination htw
  have e₂ : t • (c - w₂) + (1 - t) • (c + w₂) = c - w₁ := by
    simp only [smul_eq_mul]; linear_combination -htw
  rw [e₁] at i₁
  rw [e₂] at i₂
  simp only [smul_eq_mul] at i₁ i₂
  linarith

/-! ## One compression step ((M) Lemma 7.2 (b)) -/

/-- `σ ± ρ δ♯` are values of `T_ρ S_i f`, hence lie in `[-1, 1]`. -/
theorem compress_bounds {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (i : ι) (x : ι → Bool) :
    T ρ (secS i f) x + ρ * T ρ (fun y => |secD i f y|) x ∈ Set.Icc (-1 : ℝ) 1 ∧
      T ρ (secS i f) x - ρ * T ρ (fun y => |secD i f y|) x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hb : IsBounded (compress i f) := isBounded_of_isBoolean (isBoolean_compress hf i)
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hp := abs_le.1 (abs_T_le_one hρ hb (Function.update x i true))
  have hm := abs_le.1 (abs_T_le_one hρ hb (Function.update x i false))
  rw [T_update_true, secS_compress, secD_compress] at hp
  rw [T_update_false, secS_compress, secD_compress] at hm
  exact ⟨hp, hm⟩

/-- (M) Lemma 7.2 (b), inequality: `E Ψ(T_ρ S_i f) ≤ E Ψ(T_ρ f)` for `Ψ` concave on `[-1,1]`. -/
theorem E_T_compress_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : ι) :
    E (fun x => Ψ (T ρ (compress i f) x)) ≤ E (fun x => Ψ (T ρ f x)) := by
  rw [E_comp_T_eq Ψ ρ i (compress i f), E_comp_T_eq Ψ ρ i f, secS_compress, secD_compress]
  refine E_mono fun x => ?_
  have hw : |ρ * T ρ (secD i f) x| ≤ ρ * T ρ (fun y => |secD i f y|) x := by
    rw [abs_mul, abs_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left (abs_T_le_T_abs (by linarith) hρ1 _ x) hρ0
  obtain ⟨hp, hm⟩ := compress_bounds hf hρ0 hρ1 i x
  have := two_point_le hΨ hw hp hm
  linarith

/-- (M) Lemma 7.2 (b), strictness: if `Ψ` is strictly concave, `0 < ρ < 1` and `d_i f` takes both
values `1` and `-1`, then `E Ψ(T_ρ S_i f) < E Ψ(T_ρ f)`. -/
theorem E_T_compress_lt {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (i : ι)
    {y₁ y₂ : ι → Bool} (hy₁ : secD i f y₁ = 1) (hy₂ : secD i f y₂ = -1) :
    E (fun x => Ψ (T ρ (compress i f) x)) < E (fun x => Ψ (T ρ f x)) := by
  rw [E_comp_T_eq Ψ ρ i (compress i f), E_comp_T_eq Ψ ρ i f, secS_compress, secD_compress]
  have hle : ∀ x, |ρ * T ρ (secD i f) x| ≤ ρ * T ρ (fun y => |secD i f y|) x := by
    intro x
    rw [abs_mul, abs_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left (abs_T_le_T_abs (by linarith) hρ1.le _ x) hρ0.le
  refine E_lt_of_le_of_lt (fun x => ?_) (fun _ => true) ?_
  · obtain ⟨hp, hm⟩ := compress_bounds hf hρ0.le hρ1.le i x
    have := two_point_le hΨ.concaveOn (hle x) hp hm
    linarith
  · have hw : |ρ * T ρ (secD i f) (fun _ => true)| <
        ρ * T ρ (fun y => |secD i f y|) (fun _ => true) := by
      rw [abs_mul, abs_of_nonneg hρ0.le]
      exact mul_lt_mul_of_pos_left (abs_T_lt_T_abs (by linarith) hρ1 hy₁ hy₂ _) hρ0
    obtain ⟨hp, hm⟩ := compress_bounds hf hρ0.le hρ1.le i (fun _ => true)
    have := two_point_lt hΨ hw hp hm
    linarith

/-- (M) Lemma 7.2 (c), second part: reflections do not change `E Ψ(T_ρ f)`. -/
theorem E_T_comp_reflectMask (Ψ : ℝ → ℝ) (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) :
    E (fun x => Ψ (T ρ (fun y => f (reflectMask m y)) x)) = E (fun x => Ψ (T ρ f x)) := by
  simp only [T_comp_reflectMask]
  exact E_comp_reflectMask m (fun x => Ψ (T ρ f x))

/-! ## Iterated compression: inequality and equality case -/

theorem E_T_compressList_le {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (l : List ι) :
    E (fun x => Ψ (T ρ (compressList l f) x)) ≤ E (fun x => Ψ (T ρ f x)) := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [compressList_cons]
    exact (E_T_compress_le hΨ (isBoolean_compressList hf l) hρ0 hρ1 i).trans ih

theorem eq_reflect_of_E_T_compressList_eq {Ψ : ℝ → ℝ}
    (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {f : (ι → Bool) → ℝ} (hf : IsBoolean f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (l : List ι)
    (heq : E (fun x => Ψ (T ρ (compressList l f) x)) = E (fun x => Ψ (T ρ f x))) :
    ∃ m : ι → Bool, ∀ x, compressList l f x = f (reflectMask m x) := by
  induction l with
  | nil => exact ⟨fun _ => false, fun x => by rw [compressList_nil, reflectMask_false]⟩
  | cons i l ih =>
    rw [compressList_cons] at heq ⊢
    have hgB : IsBoolean (compressList l f) := isBoolean_compressList hf l
    have h1 := E_T_compress_le hΨ.concaveOn hgB hρ0.le hρ1.le i
    have h2 := E_T_compressList_le hΨ.concaveOn hf hρ0.le hρ1.le l
    have hg_eq : E (fun x => Ψ (T ρ (compressList l f) x)) = E (fun x => Ψ (T ρ f x)) :=
      le_antisymm h2 (by rw [← heq]; exact h1)
    obtain ⟨m, hm⟩ := ih hg_eq
    have hstep : E (fun x => Ψ (T ρ (compress i (compressList l f)) x)) =
        E (fun x => Ψ (T ρ (compressList l f) x)) := by rw [heq, hg_eq]
    have hnot : ¬ ((∃ y, secD i (compressList l f) y = 1) ∧
        (∃ y, secD i (compressList l f) y = -1)) := by
      rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
      exact (E_T_compress_lt hΨ hgB hρ0 hρ1 i hy₁ hy₂).ne hstep
    rcases compress_eq_or hgB i hnot with hc | hc
    · exact ⟨m, fun x => by rw [hc, hm]⟩
    · refine ⟨fun j => xor (unitMask i j) (m j), fun x => ?_⟩
      rw [hc, hm]
      show f (reflectMask m (reflectMask (unitMask i) x)) = _
      rw [reflectMask_comp]

/-- (M) Lemma 7.2 for a general concave `Ψ` on `[-1, 1]`. -/
theorem compression_general {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (ι → Bool) → ℝ, IsBoolean g ∧ Monotone g ∧ E g = E f ∧
      E (fun x => Ψ (T ρ g x)) ≤ E (fun x => Ψ (T ρ f x)) ∧
      (StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ → 0 < ρ → ρ < 1 →
        E (fun x => Ψ (T ρ g x)) = E (fun x => Ψ (T ρ f x)) →
        ∃ m : ι → Bool, ∀ x, g x = f (reflectMask m x)) :=
  ⟨compressList (Finset.univ : Finset ι).toList f, isBoolean_compressList hf _,
    monotone_of_monoIn fun j =>
      monoIn_compressList f _ j (Finset.mem_toList.2 (Finset.mem_univ j)),
    E_compressList f _, E_T_compressList_le hΨ hf hρ0 hρ1 _,
    fun hs h0 h1 heq => eq_reflect_of_E_T_compressList_eq hs hf h0 h1 _ heq⟩

end Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (M) Lemma 7.2, consequence: for Boolean `f` and `0 ≤ ρ ≤ 1` there is a monotone Boolean `g` with the same
mean and `E D(T_ρ g) ≤ E D(T_ρ f)`; if moreover `0 < ρ < 1` and equality holds, then `g = f ∘ R` for a
composition `R` of coordinate reflections. -/
theorem compression_main {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (ι → Bool) → ℝ, IsBoolean g ∧ Monotone g ∧ E g = E f ∧
      E (fun x => Spec.D (T ρ g x)) ≤ E (fun x => Spec.D (T ρ f x)) ∧
      (0 < ρ → ρ < 1 → E (fun x => Spec.D (T ρ g x)) = E (fun x => Spec.D (T ρ f x)) →
        ∃ m : ι → Bool, ∀ x, g x = f (reflectMask m x)) := by
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ :=
    Compression.compression_general D_strictConcaveOn.concaveOn hf hρ0 hρ1
  exact ⟨g, hgB, hgM, hgE, hgle, fun h0 h1 heq => hgeq D_strictConcaveOn h0 h1 heq⟩

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Auxiliary lemmas for `QStab.Fourier.Hypercontractive` (blueprint F4, F5)

Owner: worker W3. Everything lives in the namespace `QStab.HC`.

* Splitting off one coordinate: `ocons`, `E_option`, `T_option` (the cube `Option α → Bool` is
  `Bool × (α → Bool)`); transport along `α ≃ β`: `E_comp_equiv`, `T_comp_equiv`; the empty cube;
  and the induction principle `cube_induction` over finite index types (up to equivalence).
* Polynomial (root-free) forms of Cauchy–Schwarz, Hölder and Minkowski in `L²`, `L³` for `E`.
* The inductive steps `hc4_step`, `hc6_step` of Bonami's inequality: with `h = a + x_new b`,
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequalities
  `E_x (A + σ x B)^4 ≤ (A² + B²)²` (`σ² ≤ 1/3`) and `E_x (A + σ x B)^6 ≤ (A² + B²)³` (`σ² ≤ 1/5`),
  then Minkowski in `L²` (resp. `L³`) and the induction hypothesis; and the resulting
  inequalities `hc4_all`, `hc6_all` for every finite index type.
* Combinatorics for the Gaussian domination of Rademacher moments: the even part of
  `(z + β)^{2k}`, and `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`.
* The semigroup law `T_a T_b = T_{ab}` and the level bound `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²`.
-/

namespace QStab

open Finset

open scoped Nat

universe u v

namespace HC

/-! ## Splitting off one coordinate -/

section Split

variable {α : Type u}

/-- Prepend a value `c` for the new coordinate `none` of `Option α`. -/
def ocons (c : Bool) (x : α → Bool) : Option α → Bool := fun o => Option.elim o c x

@[simp] lemma ocons_none (c : Bool) (x : α → Bool) : ocons c x none = c := rfl

@[simp] lemma ocons_some (c : Bool) (x : α → Bool) (i : α) : ocons c x (some i) = x i := rfl

/-- `(Option α → Bool) ≃ Bool × (α → Bool)`. -/
def optCube : (Option α → Bool) ≃ Bool × (α → Bool) where
  toFun y := (y none, fun i => y (some i))
  invFun p := ocons p.1 p.2
  left_inv y := by funext o; cases o <;> rfl
  right_inv _ := rfl

variable [Fintype α] [DecidableEq α]

lemma sum_cube_option (F : (Option α → Bool) → ℝ) :
    ∑ y, F y = ∑ x, F (ocons true x) + ∑ x, F (ocons false x) := by
  rw [← Equiv.sum_comp (optCube (α := α)).symm F, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Averaging over `Option α → Bool` = averaging over the new coordinate, then over `α → Bool`. -/
lemma E_option (F : (Option α → Bool) → ℝ) :
    E F = (E (fun x => F (ocons true x)) + E (fun x => F (ocons false x))) / 2 := by
  unfold E
  rw [sum_cube_option, Fintype.card_option, pow_succ]
  field_simp

/-- `T_ρ h = T_ρ a + ρ x_new T_ρ b` with `a, b` the two sections of `h` in the new coordinate. -/
lemma T_option (ρ : ℝ) (h : (Option α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T ρ h (ocons c x) = T ρ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
      ρ * sgn c * T ρ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x := by
  unfold T
  rw [sum_cube_option]
  simp only [Fintype.prod_option, ocons_none, ocons_some]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases c <;> simp [kfac, sgn] <;> ring

variable {β : Type v} [Fintype β] [DecidableEq β]

lemma E_comp_equiv (e : α ≃ β) (g : (β → Bool) → ℝ) :
    E (fun x : α → Bool => g (x ∘ e.symm)) = E g := by
  unfold E
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => rfl)

lemma T_comp_equiv (e : α ≃ β) (ρ : ℝ) (h : (β → Bool) → ℝ) (x : α → Bool) :
    T ρ (fun y : α → Bool => h (y ∘ e.symm)) x = T ρ h (x ∘ e.symm) := by
  unfold T
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun y => ?_)
  congr 1
  exact (Equiv.prod_comp e.symm (fun i => kfac ρ (x i) (y i))).symm

lemma E_of_isEmpty [IsEmpty α] (g : (α → Bool) → ℝ) (x : α → Bool) : E g = g x := by
  unfold E
  rw [Fintype.card_eq_zero, pow_zero, div_one, Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

lemma T_of_isEmpty [IsEmpty α] (ρ : ℝ) (h : (α → Bool) → ℝ) (x : α → Bool) : T ρ h x = h x := by
  unfold T
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  exact Subsingleton.elim _ _

end Split

/-- Induction over finite index types (with decidable equality), up to equivalence. -/
theorem cube_induction {P : ∀ (α : Type u) [Fintype α] [DecidableEq α], Prop}
    (of_equiv : ∀ (α β : Type u) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      α ≃ β → P α → P β)
    (h_empty : ∀ (α : Type u) [Fintype α] [DecidableEq α] [IsEmpty α], P α)
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α], P α → P (Option α))
    (α : Type u) [Fintype α] [DecidableEq α] : P α := by
  have key : ∀ (γ : Type u) [Finite γ], ∀ [Fintype γ] [DecidableEq γ], P γ := by
    intro γ _
    refine Finite.induction_empty_option
      (P := fun γ => ∀ [Fintype γ] [DecidableEq γ], P γ) ?_ ?_ ?_ γ
    · intro α β e hα _ _
      let _ : Fintype α := Fintype.ofEquiv β e.symm
      let _ : DecidableEq α := Classical.decEq α
      exact of_equiv α β e hα
    · intro _ _
      exact h_empty PEmpty
    · intro α _ hα _ _
      let _ : DecidableEq α := Classical.decEq α
      convert h_option α hα
  exact key α

/-! ## Cauchy–Schwarz, Hölder and Minkowski for `E` (polynomial forms) -/

section Ineq

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma E_nonneg_of {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E f := by
  have := E_mono (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [E_const] at this

lemma eq_zero_of_E_nonpos {f : (α → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) (h : E f ≤ 0)
    (x : α → Bool) : f x = 0 := by
  by_contra hx
  have hlt : (fun _ => (0 : ℝ)) x < f x := lt_of_le_of_ne (hf x) (Ne.symm hx)
  have := E_lt_of_le_of_lt (f := fun _ => (0 : ℝ)) (g := f) hf x hlt
  rw [E_const] at this
  linarith

lemma E_half_add (f g : (α → Bool) → ℝ) : (E f + E g) / 2 = E (fun x => (f x + g x) / 2) := by
  have h1 := E_smul (1 / 2) (fun x => f x + g x)
  rw [E_add] at h1
  rw [show (fun x => (f x + g x) / 2) = (fun x => 1 / 2 * (f x + g x)) from
    funext fun x => by ring, h1]
  ring

lemma E_finset_sum {κ : Type*} (s : Finset κ) (g : κ → (α → Bool) → ℝ) :
    E (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, E (g j) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy–Schwarz for `E`. -/
lemma E_mul_sq_le (u w : (α → Bool) → ℝ) :
    E (fun x => u x * w x) ^ 2 ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := by
  unfold E
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Minkowski's inequality in `L²`: `‖u + w‖₂ ≤ ‖u‖₂ + ‖w‖₂` (squared). -/
lemma E_add_sq_le {u w : (α → Bool) → ℝ} {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 2) ≤ P ^ 2) (hw : E (fun x => w x ^ 2) ≤ Q ^ 2) :
    E (fun x => (u x + w x) ^ 2) ≤ (P + Q) ^ 2 := by
  have h1 : E (fun x => (u x + w x) ^ 2) =
      E (fun x => u x ^ 2) + 2 * E (fun x => u x * w x) + E (fun x => w x ^ 2) := by
    rw [show (fun x => (u x + w x) ^ 2) =
      (fun x => u x ^ 2 + 2 * (u x * w x) + w x ^ 2) from funext fun x => by ring,
      E_add, E_add, E_smul]
  have hw0 : 0 ≤ E (fun x => w x ^ 2) := E_nonneg_of fun x => sq_nonneg _
  have h2 : E (fun x => u x * w x) ^ 2 ≤ (P * Q) ^ 2 := by
    calc _ ≤ E (fun x => u x ^ 2) * E (fun x => w x ^ 2) := E_mul_sq_le u w
      _ ≤ P ^ 2 * Q ^ 2 := mul_le_mul hu hw hw0 (sq_nonneg _)
      _ = (P * Q) ^ 2 := by ring
  have h3 : E (fun x => u x * w x) ≤ P * Q := by
    nlinarith [mul_nonneg hP hQ]
  rw [h1]
  nlinarith

/-- Hölder's inequality `E[u² w] ≤ ‖u‖₃² ‖w‖₃` for `u, w ≥ 0`. -/
lemma E_sq_mul_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => u x ^ 2 * w x) ≤ P ^ 2 * Q := by
  rcases hP.eq_or_lt with rfl | hP'
  · have hz : ∀ x, u x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => u x ^ 3) (fun x => pow_nonneg (hu0 x) 3)
        (by simpa using hu) x
      simpa using this
    simp [hz, E_const]
  rcases hQ.eq_or_lt with rfl | hQ'
  · have hz : ∀ x, w x = 0 := fun x => by
      have := eq_zero_of_E_nonpos (f := fun x => w x ^ 3) (fun x => pow_nonneg (hw0 x) 3)
        (by simpa using hw) x
      simpa using this
    simp [hz, E_const]
  -- AM-GM: `3 X² Y ≤ 2 X³ + Y³` with `X = Q u`, `Y = P w`.
  have key : ∀ x, 3 * P * Q ^ 2 * (u x ^ 2 * w x) ≤ 2 * Q ^ 3 * u x ^ 3 + P ^ 3 * w x ^ 3 := by
    intro x
    have hX := mul_nonneg hQ (hu0 x)
    have hY := mul_nonneg hP (hw0 x)
    nlinarith [mul_nonneg (sq_nonneg (Q * u x - P * w x)) (add_nonneg (add_nonneg hX hX) hY)]
  have h1 := E_mono key
  rw [E_smul, E_add, E_smul, E_smul] at h1
  have h2 : 3 * P * Q ^ 2 * E (fun x => u x ^ 2 * w x) ≤ 3 * P * Q ^ 2 * (P ^ 2 * Q) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 * Q ^ 3)
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 3)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Minkowski's inequality in `L³`: `‖u + w‖₃ ≤ ‖u‖₃ + ‖w‖₃` (cubed), for `u, w ≥ 0`. -/
lemma E_add_cube_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 3) ≤ P ^ 3) (hw : E (fun x => w x ^ 3) ≤ Q ^ 3) :
    E (fun x => (u x + w x) ^ 3) ≤ (P + Q) ^ 3 := by
  have h1 : E (fun x => (u x + w x) ^ 3) = E (fun x => u x ^ 3) +
      3 * E (fun x => u x ^ 2 * w x) + 3 * E (fun x => w x ^ 2 * u x) + E (fun x => w x ^ 3) := by
    rw [show (fun x => (u x + w x) ^ 3) = (fun x => u x ^ 3 + 3 * (u x ^ 2 * w x) +
      3 * (w x ^ 2 * u x) + w x ^ 3) from funext fun x => by ring,
      E_add, E_add, E_add, E_smul, E_smul]
  have h2 := E_sq_mul_le hu0 hw0 hP hQ hu hw
  have h3 := E_sq_mul_le hw0 hu0 hQ hP hw hu
  rw [h1]
  nlinarith

end Ineq

/-! ## Bonami's inequality for `p = 4, 6` -/

section Bonami

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- An even moment of `T_σ h` on `Option α`, split over the new coordinate. -/
lemma E_T_pow_option (σ : ℝ) (h : (Option α → Bool) → ℝ) (n : ℕ) :
    E (fun x => T σ h x ^ n) = E (fun x =>
      ((T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x +
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n +
       (T σ (fun y => (h (ocons true y) + h (ocons false y)) / 2) x -
          σ * T σ (fun y => (h (ocons true y) - h (ocons false y)) / 2) x) ^ n) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  rw [T_option, T_option]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

/-- `‖h‖₂² = ‖a‖₂² + ‖b‖₂²` for the sections `a, b` of `h` in the new coordinate. -/
lemma E_sq_option (h : (Option α → Bool) → ℝ) :
    E (fun x => h x ^ 2) = E (fun x => ((h (ocons true x) + h (ocons false x)) / 2) ^ 2) +
      E (fun x => ((h (ocons true x) - h (ocons false x)) / 2) ^ 2) := by
  rw [E_option, E_half_add, ← E_add]
  congr 1
  funext x
  ring

lemma hc4_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 4) ≤ E (fun x => g x ^ 2) ^ 2)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 2) ≤ E (fun x => a x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 2) = (fun x => T σ a x ^ 4) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 2) ≤ E (fun x => b x ^ 2) ^ 2 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 2) = (fun x => T σ b x ^ 4) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 2) := by
        -- two-point inequality: `A⁴ + 6σ²A²B² + σ⁴B⁴ ≤ (A² + B²)²`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        nlinarith [mul_nonneg (mul_nonneg hA2 hB2) (by linarith : (0 : ℝ) ≤ 2 - 6 * σ ^ 2),
          mul_nonneg (pow_nonneg hB2 2) (by nlinarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 2)]
    _ ≤ _ := E_add_sq_le (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _)
          hA hB

lemma hc6_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 6) ≤ E (fun x => g x ^ 2) ^ 3)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  rw [E_T_pow_option, E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (ocons true y) + h (ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (ocons true y) - h (ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 3) ≤ E (fun x => a x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 3) = (fun x => T σ a x ^ 6) from
      funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 3) ≤ E (fun x => b x ^ 2) ^ 3 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 3) = (fun x => T σ b x ^ 6) from
      funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 3) := by
        -- two-point inequality: `A⁶ + 15σ²A⁴B² + 15σ⁴A²B⁴ + σ⁶B⁶ ≤ (A² + B²)³`
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 25 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 125 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hA2 2) hB2)
            (by linarith : (0 : ℝ) ≤ 3 - 15 * σ ^ 2),
          mul_nonneg (mul_nonneg hA2 (pow_nonneg hB2 2))
            (by linarith : (0 : ℝ) ≤ 3 - 15 * (σ ^ 2) ^ 2),
          mul_nonneg (pow_nonneg hB2 3) (by linarith : (0 : ℝ) ≤ 1 - (σ ^ 2) ^ 3)]
    _ ≤ _ := E_add_cube_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (E_nonneg_of fun x => sq_nonneg _) (E_nonneg_of fun x => sq_nonneg _) hA hB

end Bonami

/-- Bonami's inequality `E (T_σ h)^4 ≤ (E h²)²` for `σ² ≤ 1/3`, on every finite index type. -/
theorem hc4_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 4) = (fun x => T σ h (x ∘ e.symm) ^ 4)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 4), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc4_step hσ ih h

/-- Bonami's inequality `E (T_σ h)^6 ≤ (E h²)³` for `σ² ≤ 1/5`, on every finite index type. -/
theorem hc6_all {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (α : Type u) [Fintype α] [DecidableEq α]
    (h : (α → Bool) → ℝ) : E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 := by
  revert h
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 6) = (fun x => T σ h (x ∘ e.symm) ^ 6)
      from funext fun x => by rw [T_comp_equiv e σ h x]] at this
    rwa [E_comp_equiv e (fun z => T σ h z ^ 6), E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [E_of_isEmpty _ (fun _ => true), E_of_isEmpty _ (fun _ => true), T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc6_step hσ ih h

/-! ## Semigroup law and the level bound -/

section Semigroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The semigroup law `T_a ∘ T_b = T_{ab}`. -/
lemma T_T (a b : ℝ) (h : (ι → Bool) → ℝ) (x : ι → Bool) : T a (T b h) x = T (a * b) h x := by
  rw [fourier_expansion (T a (T b h)) x, fourier_expansion (T (a * b) h) x]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T, fc_T, mul_pow]
  ring

/-- `‖T_τ h‖₂² ≤ τ^{2d} ‖h‖₂²` for `h` supported on Fourier levels `≥ d` and `τ² ≤ 1`. -/
lemma E_T_sq_le_of_level {τ : ℝ} (hτ : τ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T τ h x ^ 2) ≤ (τ ^ 2) ^ d * E (fun x => h x ^ 2) := by
  rw [show (fun x => T τ h x ^ 2) = (fun x => T τ h x * T τ h x) from funext fun x => by ring,
    show (fun x => h x ^ 2) = (fun x => h x * h x) from funext fun x => by ring,
    plancherel, plancherel, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fc_T]
  by_cases hS : S.card < d
  · rw [hd S hS]
    simp
  · have hp : (τ ^ 2) ^ S.card ≤ (τ ^ 2) ^ d :=
      pow_le_pow_of_le_one (sq_nonneg τ) hτ (not_lt.mp hS)
    calc τ ^ S.card * fc h S * (τ ^ S.card * fc h S) = (τ ^ 2) ^ S.card * (fc h S * fc h S) := by
          rw [← pow_mul, mul_comm 2 S.card, pow_mul]
          ring
      _ ≤ (τ ^ 2) ^ d * (fc h S * fc h S) := mul_le_mul_of_nonneg_right hp (mul_self_nonneg _)

end Semigroup

/-! ## Combinatorics for Rademacher moments -/

section Comb

lemma sum_range_even_odd (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k + 1), f m =
      ∑ j ∈ range (k + 1), f (2 * j) + ∑ j ∈ range k, f (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => f (2 * j)) (k + 1),
      Finset.sum_range_succ (fun j => f (2 * j + 1)) k,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    ring

/-- The even part of `(z + β)^{2k}`: `((z+β)^{2k} + (z-β)^{2k})/2 = Σ_j C(2k,2j) β^{2j} z^{2k-2j}`. -/
lemma even_part_pow (z β : ℝ) (k : ℕ) :
    ((z + β) ^ (2 * k) + (z - β) ^ (2 * k)) / 2 =
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z ^ (2 * (k - j)) := by
  have h1 : (z + β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), β ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [add_comm, add_pow]
  have h2 : (z - β) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), (-β) ^ m * z ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_div, sum_range_even_odd]
  have hodd : ∀ j ∈ range k, (β ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ) + (-β) ^ (2 * j + 1) * z ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ)) / 2 = 0 := by
    intro j _
    rw [Odd.neg_pow ⟨j, rfl⟩]
    ring
  rw [Finset.sum_eq_zero hodd, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Even.neg_pow ⟨j, by ring⟩, show 2 * k - 2 * j = 2 * (k - j) by omega]
  ring

lemma factorial_two_mul_eq (n : ℕ) : (2 * n)! = 2 ^ n * n ! * (2 * n - 1)‼ := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      Nat.doubleFactorial_two_mul, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- `C(2k,2j) (2j-1)!! (2k-2j-1)!! = C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_eq (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ = k.choose j * (2 * k - 1)‼ := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * k by omega)
  rw [show 2 * k - 2 * j = 2 * (k - j) by omega, factorial_two_mul_eq, factorial_two_mul_eq,
    factorial_two_mul_eq] at hfac
  have hk := Nat.choose_mul_factorial_mul_factorial hj
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ k * j ! * (k - j)! by positivity)
  calc 2 ^ k * j ! * (k - j)! * ((2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼)
      = (2 * k).choose (2 * j) * (2 ^ j * j ! * (2 * j - 1)‼) *
          (2 ^ (k - j) * (k - j)! * (2 * (k - j) - 1)‼) := by rw [hpow]; ring
    _ = 2 ^ k * k ! * (2 * k - 1)‼ := hfac
    _ = 2 ^ k * j ! * (k - j)! * (k.choose j * (2 * k - 1)‼) := by rw [← hk]; ring

/-- The coefficient comparison `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`. -/
lemma choose_mul_dfac_le (k j : ℕ) (hj : j ≤ k) :
    (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼ ≤ k.choose j * (2 * k - 1)‼ := by
  rw [← choose_mul_dfac_eq k j hj]
  have h1 : 1 ≤ (2 * j - 1)‼ := Nat.doubleFactorial_pos _
  calc (2 * k).choose (2 * j) * (2 * (k - j) - 1)‼
      = (2 * k).choose (2 * j) * 1 * (2 * (k - j) - 1)‼ := by ring
    _ ≤ (2 * k).choose (2 * j) * (2 * j - 1)‼ * (2 * (k - j) - 1)‼ := by gcongr

end Comb

section EvenPart

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- `E[((z+β)^{2k} + (z-β)^{2k})/2] = Σ_j C(2k,2j) β^{2j} E z^{2k-2j}`. -/
lemma E_even_part (z : (α → Bool) → ℝ) (β : ℝ) (k : ℕ) :
    E (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) =
      ∑ j ∈ range (k + 1),
        ((2 * k).choose (2 * j) * β ^ (2 * j)) * E (fun x => z x ^ (2 * (k - j))) := by
  rw [show (fun x => ((z x + β) ^ (2 * k) + (z x - β) ^ (2 * k)) / 2) = (fun x =>
      ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) * β ^ (2 * j)) * z x ^ (2 * (k - j))) from
      funext fun x => even_part_pow (z x) β k, E_finset_sum]
  simp only [E_smul]

end EvenPart

end HC

end QStab

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Hypercontractivity for `p = 4, 6` and Rademacher moments (blueprint F4, F5)

Contracts:
* Bonami's hypercontractive inequality `‖T_σ h‖_p ≤ ‖h‖_2` for `(p, σ²) = (4, 1/3), (6, 1/5)`, stated without
  `rpow` as `E (T_σ h)^4 ≤ (E h²)²` and `E (T_σ h)^6 ≤ (E h²)³` ((M) (7.1), [17, Ch. 9]); suggested proof:
  induction over coordinates, the two-point coefficient comparison, Minkowski in `L²`/`L³`.
* The consequence (7.2) for functions supported on Fourier levels `≥ d`.
* Moments of Rademacher sums `Z = Σ_i b_i x_i`: exact `E Z^{2m}` for `m ≤ 5` in power sums
  `σ_p = Σ_i b_i^p` ((M) Lemma 7.5 proof), and `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m` ((M) Lemma 7.4).

Proofs (worker W3; helpers in `QStab/Fourier/HCAux.lean`, namespace `QStab.HC`):
* Bonami: induction over the coordinates (`HC.cube_induction`); writing `h = a + x_new b`, one has
  `T_σ h = T_σ a + σ x_new T_σ b`, the two-point inequality bounds the average over `x_new` of
  `(T_σ h)^{2k}` by `((T_σ a)² + (T_σ b)²)^k`, and Minkowski in `L^k` (`k = 2, 3`, polynomial forms
  of Cauchy–Schwarz/Hölder) plus the induction hypothesis give `(E a² + E b²)^k = (E h²)^k`.
* (7.2): `T_ρ = T_σ T_{ρ/σ}` with `σ² = 1/(p-1)` (semigroup law `HC.T_T`, from the Walsh expansion), and
  `E (T_τ h)² = Σ_S τ^{2|S|} ĥ(S)² ≤ τ^{2d} E h²` (`HC.E_T_sq_le_of_level`); `ρ = 0` needs no special case.
* Rademacher moments: induction over the coordinates (`HC.radSum_induction`); adding a coordinate with
  weight `β` gives `E Z^{2k} = Σ_j C(2k,2j) β^{2j} E Z'^{2k-2j}` (odd powers cancel). The exact moments
  follow by `ring`; the Gaussian domination uses `C(2k,2j) (2k-2j-1)!! ≤ C(k,j) (2k-1)!!`
  (`HC.choose_mul_dfac_le`) and the binomial theorem.
-/

namespace QStab

open Finset

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Hypercontractivity -/

theorem hypercontractive_four {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 3) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 4) ≤ E (fun x => h x ^ 2) ^ 2 :=
  HC.hc4_all hσ ι h

theorem hypercontractive_six {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 5) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 6) ≤ E (fun x => h x ^ 2) ^ 3 :=
  HC.hc6_all hσ ι h

/-- (M) (7.2) for `p = 4`: if `ĥ(S) = 0` for `|S| < d` and `3ρ² ≤ 1`, then
`E (T_ρ h)^4 ≤ (3ρ²)^{2d} (E h²)²`. -/
theorem hypercontractive_four_level {ρ : ℝ} (hρ : 3 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 4) ≤ (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
  -- `T_ρ = T_σ T_τ` with `σ = √3/3 = 3^{-1/2}` and `τ = √3 ρ`.
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 3 / 3) ^ 2 ≤ 1 / 3 := by
    rw [div_pow, hs3]
    norm_num
  have hτ : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, hs3]
  have hστ : Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = ρ := by
    rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = Real.sqrt 3 ^ 2 / 3 * ρ by ring, hs3]
    ring
  have hT : (fun x => T ρ h x ^ 4) =
      (fun x => T (Real.sqrt 3 / 3) (T (Real.sqrt 3 * ρ) h) x ^ 4) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_four hσ (T (Real.sqrt 3 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 3 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) ^ 2 := h1
    _ ≤ ((3 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 2 := by gcongr
    _ = (3 * ρ ^ 2) ^ (2 * d) * E (fun x => h x ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]

/-- (M) (7.2) for `p = 6`: if `ĥ(S) = 0` for `|S| < d` and `5ρ² ≤ 1`, then
`E (T_ρ h)^6 ≤ (5ρ²)^{3d} (E h²)³`. -/
theorem hypercontractive_six_level {ρ : ℝ} (hρ : 5 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 6) ≤ (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
  -- `T_ρ = T_σ T_τ` with `σ = √5/5 = 5^{-1/2}` and `τ = √5 ρ`.
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 5 / 5) ^ 2 ≤ 1 / 5 := by
    rw [div_pow, hs5]
    norm_num
  have hτ : (Real.sqrt 5 * ρ) ^ 2 = 5 * ρ ^ 2 := by rw [mul_pow, hs5]
  have hστ : Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = ρ := by
    rw [show Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = Real.sqrt 5 ^ 2 / 5 * ρ by ring, hs5]
    ring
  have hT : (fun x => T ρ h x ^ 6) =
      (fun x => T (Real.sqrt 5 / 5) (T (Real.sqrt 5 * ρ) h) x ^ 6) := by
    funext x
    rw [HC.T_T, hστ]
  have h1 := hypercontractive_six hσ (T (Real.sqrt 5 * ρ) h)
  have h2 := HC.E_T_sq_le_of_level (τ := Real.sqrt 5 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) := HC.E_nonneg_of fun x => sq_nonneg _
  rw [hT]
  calc _ ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) ^ 3 := h1
    _ ≤ ((5 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 3 := by gcongr
    _ = (5 * ρ ^ 2) ^ (3 * d) * E (fun x => h x ^ 2) ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm d 3]

/-! ## Rademacher sums -/

/-- The Rademacher sum `Z(x) = Σ_i b_i x_i`. -/
def radSum (b : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, b i * sgn (x i)

/-- Power sums `σ_p = Σ_i b_i^p`. -/
def pow_sum (b : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, b i ^ p

namespace HC

section Rad

variable {α : Type u} [Fintype α]

lemma radSum_ocons (b : Option α → ℝ) (c : Bool) (x : α → Bool) :
    radSum b (ocons c x) = radSum (fun i => b (some i)) x + b none * sgn c := by
  simp only [radSum, Fintype.sum_option, ocons_none, ocons_some]
  ring

lemma pow_sum_option (b : Option α → ℝ) (p : ℕ) :
    pow_sum b p = b none ^ p + pow_sum (fun i => b (some i)) p := by
  simp only [pow_sum, Fintype.sum_option]

lemma pow_sum_two_nonneg (b : α → ℝ) : 0 ≤ pow_sum b 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (b i)

/-- Adding a coordinate of weight `β = b none`: `E Z^k = E[((Z' + β)^k + (Z' - β)^k)/2]`. -/
lemma E_radSum_pow_option [DecidableEq α] (b : Option α → ℝ) (k : ℕ) :
    E (fun x => radSum b x ^ k) = E (fun x => ((radSum (fun i => b (some i)) x + b none) ^ k +
      (radSum (fun i => b (some i)) x - b none) ^ k) / 2) := by
  rw [E_option, E_half_add]
  congr 1
  funext x
  simp only [radSum_ocons, sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg,
    ← sub_eq_add_neg]

variable {β : Type*} [Fintype β]

lemma radSum_comp_equiv (e : α ≃ β) (b : β → ℝ) (x : α → Bool) :
    radSum (b ∘ e) x = radSum b (x ∘ e.symm) := by
  unfold radSum
  rw [← Equiv.sum_comp e (fun j => b j * sgn ((x ∘ e.symm) j))]
  simp

lemma pow_sum_comp_equiv (e : α ≃ β) (b : β → ℝ) (p : ℕ) : pow_sum (b ∘ e) p = pow_sum b p := by
  unfold pow_sum
  exact Equiv.sum_comp e (fun j => b j ^ p)

end Rad

/-- Induction principle for statements about the moments `k ↦ E Z^k` and power sums `p ↦ σ_p` of a
Rademacher sum, over all finite index types. -/
theorem radSum_induction {Φ : (ℕ → ℝ) → (ℕ → ℝ) → Prop}
    (h_empty : Φ (fun k => (0 : ℝ) ^ k) (fun _ => 0))
    (h_option : ∀ (α : Type u) [Fintype α] [DecidableEq α] (b : Option α → ℝ),
      Φ (fun k => E (fun x => radSum (fun i => b (some i)) x ^ k))
        (pow_sum (fun i => b (some i))) →
      Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b))
    (α : Type u) [Fintype α] [DecidableEq α] (b : α → ℝ) :
    Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b) := by
  revert b
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ b : α → ℝ, Φ (fun k => E (fun x => radSum b x ^ k)) (pow_sum b)) ?_ ?_ ?_ α
  · intro α β _ _ _ _ e hα b
    have h1 := hα (b ∘ e)
    have hm : (fun k => E (fun x => radSum (b ∘ e) x ^ k)) =
        (fun k => E (fun x => radSum b x ^ k)) := by
      funext k
      rw [← E_comp_equiv e (fun z => radSum b z ^ k)]
      congr 1
      funext x
      rw [radSum_comp_equiv]
    have hp : pow_sum (b ∘ e) = pow_sum b := funext fun p => pow_sum_comp_equiv e b p
    rwa [hm, hp] at h1
  · intro α _ _ _ b
    have hm : (fun k => E (fun x => radSum b x ^ k)) = fun k => (0 : ℝ) ^ k := by
      funext k
      rw [E_of_isEmpty _ (fun _ => true)]
      simp [radSum]
    have hp : pow_sum b = fun _ => 0 := by
      funext p
      simp [pow_sum]
    rw [hm, hp]
    exact h_empty
  · intro α _ _ ih b
    exact h_option α b (ih _)

end HC

theorem E_radSum_pow_two (b : ι → ℝ) : E (fun x => radSum b x ^ 2) = pow_sum b 2 := by
  refine HC.radSum_induction (Φ := fun M s => M 2 = s 2) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  rw [HC.E_radSum_pow_option, HC.pow_sum_option, ← ih]
  generalize radSum (fun i => b (some i)) = z
  rw [show (fun x => ((z x + b none) ^ 2 + (z x - b none) ^ 2) / 2) =
    (fun x => z x ^ 2 + b none ^ 2) from funext fun x => by ring, E_add, E_const]
  ring

theorem E_radSum_pow_four (b : ι → ℝ) :
    E (fun x => radSum b x ^ 4) = 3 * pow_sum b 2 ^ 2 - 2 * pow_sum b 4 := by
  refine HC.radSum_induction (Φ := fun M s => M 4 = 3 * s 2 ^ 2 - 2 * s 4) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 ⊢
  rw [show (fun x => ((z x + b none) ^ 4 + (z x - b none) ^ 4) / 2) =
    (fun x => z x ^ 4 + 6 * b none ^ 2 * z x ^ 2 + b none ^ 4) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2]
  ring

theorem E_radSum_pow_six (b : ι → ℝ) :
    E (fun x => radSum b x ^ 6) =
      15 * pow_sum b 2 ^ 3 - 30 * pow_sum b 2 * pow_sum b 4 + 16 * pow_sum b 6 := by
  refine HC.radSum_induction (Φ := fun M s => M 6 = 15 * s 2 ^ 3 - 30 * s 2 * s 4 + 16 * s 6)
    (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 ⊢
  rw [show (fun x => ((z x + b none) ^ 6 + (z x - b none) ^ 6) / 2) =
    (fun x => z x ^ 6 + 15 * b none ^ 2 * z x ^ 4 + 15 * b none ^ 4 * z x ^ 2 + b none ^ 6) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4]
  ring

theorem E_radSum_pow_eight (b : ι → ℝ) :
    E (fun x => radSum b x ^ 8) =
      105 * pow_sum b 2 ^ 4 - 420 * pow_sum b 2 ^ 2 * pow_sum b 4 + 140 * pow_sum b 4 ^ 2 +
        448 * pow_sum b 2 * pow_sum b 6 - 272 * pow_sum b 8 := by
  refine HC.radSum_induction (Φ := fun M s => M 8 = 105 * s 2 ^ 4 - 420 * s 2 ^ 2 * s 4 +
    140 * s 4 ^ 2 + 448 * s 2 * s 6 - 272 * s 8) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 ⊢
  rw [show (fun x => ((z x + b none) ^ 8 + (z x - b none) ^ 8) / 2) =
    (fun x => z x ^ 8 + 28 * b none ^ 2 * z x ^ 6 + 70 * b none ^ 4 * z x ^ 4 +
      28 * b none ^ 6 * z x ^ 2 + b none ^ 8) from funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6]
  ring

theorem E_radSum_pow_ten (b : ι → ℝ) :
    E (fun x => radSum b x ^ 10) =
      945 * pow_sum b 2 ^ 5 - 6300 * pow_sum b 2 ^ 3 * pow_sum b 4 +
        6300 * pow_sum b 2 * pow_sum b 4 ^ 2 + 10080 * pow_sum b 2 ^ 2 * pow_sum b 6 -
        6720 * pow_sum b 4 * pow_sum b 6 - 12240 * pow_sum b 2 * pow_sum b 8 + 7936 * pow_sum b 10 := by
  refine HC.radSum_induction (Φ := fun M s => M 10 = 945 * s 2 ^ 5 - 6300 * s 2 ^ 3 * s 4 +
    6300 * s 2 * s 4 ^ 2 + 10080 * s 2 ^ 2 * s 6 - 6720 * s 4 * s 6 - 12240 * s 2 * s 8 +
    7936 * s 10) (by simp) ?_ ι b
  intro α _ _ b ih
  simp only at ih ⊢
  have h2 := E_radSum_pow_two (fun i => b (some i))
  have h4 := E_radSum_pow_four (fun i => b (some i))
  have h6 := E_radSum_pow_six (fun i => b (some i))
  have h8 := E_radSum_pow_eight (fun i => b (some i))
  rw [HC.E_radSum_pow_option]
  simp only [HC.pow_sum_option]
  generalize radSum (fun i => b (some i)) = z at ih h2 h4 h6 h8 ⊢
  rw [show (fun x => ((z x + b none) ^ 10 + (z x - b none) ^ 10) / 2) =
    (fun x => z x ^ 10 + 45 * b none ^ 2 * z x ^ 8 + 210 * b none ^ 4 * z x ^ 6 +
      210 * b none ^ 6 * z x ^ 4 + 45 * b none ^ 8 * z x ^ 2 + b none ^ 10) from
    funext fun x => by ring]
  simp only [E_add, E_smul, E_const]
  rw [ih, h2, h4, h6, h8]
  ring

/-- Gaussian domination of even moments: `E Z^{2m} ≤ (2m-1)!! (Σ b_i²)^m`. -/
theorem E_radSum_pow_le (b : ι → ℝ) (m : ℕ) :
    E (fun x => radSum b x ^ (2 * m)) ≤ ((2 * m - 1).doubleFactorial : ℝ) * pow_sum b 2 ^ m := by
  refine HC.radSum_induction
    (Φ := fun M s => ∀ k : ℕ, M (2 * k) ≤ ((2 * k - 1).doubleFactorial : ℝ) * s 2 ^ k)
    ?_ ?_ ι b m
  · intro k
    rcases k with _ | k
    · simp
    · simp
  · intro α _ _ b ih k
    simp only at ih ⊢
    rw [HC.E_radSum_pow_option, HC.E_even_part, HC.pow_sum_option, add_pow, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoef : ((2 * k).choose (2 * j) : ℝ) * ((2 * (k - j) - 1).doubleFactorial : ℝ) ≤
        (k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
      exact_mod_cast HC.choose_mul_dfac_le k j hjk
    have hs := HC.pow_sum_two_nonneg (fun i => b (some i))
    have hβ : 0 ≤ b none ^ (2 * j) := by
      rw [pow_mul]
      positivity
    have hprod : 0 ≤ b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j) :=
      mul_nonneg hβ (pow_nonneg hs _)
    calc ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          E (fun x => radSum (fun i => b (some i)) x ^ (2 * (k - j)))
        ≤ ((2 * k).choose (2 * j) * b none ^ (2 * j)) *
          (((2 * (k - j) - 1).doubleFactorial : ℝ) *
            pow_sum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_left (ih (k - j)) (mul_nonneg (Nat.cast_nonneg _) hβ)
      _ = ((2 * k).choose (2 * j) * ((2 * (k - j) - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j)) := by ring
      _ ≤ ((k.choose j : ℝ) * ((2 * k - 1).doubleFactorial : ℝ)) *
          (b none ^ (2 * j) * pow_sum (fun i => b (some i)) 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_right hcoef hprod
      _ = ((2 * k - 1).doubleFactorial : ℝ) * ((b none ^ 2) ^ j *
          pow_sum (fun i => b (some i)) 2 ^ (k - j) * (k.choose j : ℝ)) := by
        rw [← pow_mul]
        ring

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
# From Boolean to bounded inputs ((C) Lemma `hull`; blueprint A9)

A balanced `[-1,1]`-valued function on a nonempty cube is reduced to balanced Boolean functions: if `f` has two
coordinates with values in `(-1, 1)`, move along `e_x - e_y`; `t ↦ E D(T_ρ (f + t(e_x - e_y)))` is concave
(strictly if `ρ ≠ 0`, since `T_ρ` is injective and `D` strictly concave), so one endpoint, which has fewer
fractional values, is no larger. A balanced function with exactly one fractional value does not exist
(parity of `Σ_x f x` when `2^n` is even). Induction on the number of fractional values.
-/

namespace QStab

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## Proof plan

* `Hull.fracPts f` is the finset of points `x` with `|f x| < 1`. A bounded `f` with no fractional point is
  Boolean (`Hull.isBoolean_of_fracPts_eq_empty`).
* Parity (`Hull.card_fracPts_ne_one`): if `x₀` is the only fractional point of a balanced bounded `f`, then all
  other `2^n - 1` values are `±1`, so `f x₀ = 2^n - 1 - 2c` (`c` = number of `+1` values) is an odd integer, which
  contradicts `|f x₀| < 1`.
* Splitting (`Hull.exists_split`): for two fractional points `x ≠ y`, `f_t = f + t (1_x - 1_y)` is balanced and
  bounded for `t ∈ [t₋, t₊]`, `t₋ = max(-1 - f x, f y - 1) < 0 < t₊ = min(1 - f x, 1 + f y)`; at each endpoint
  `x` or `y` takes a value `±1`, so `f_{t±}` have strictly fewer fractional points, and
  `f = a f_{t₋} + b f_{t₊}` with `a = t₊/(t₊ - t₋)`, `b = -t₋/(t₊ - t₋)`.
* Concavity (`Hull.E_D_comb`, `Hull.E_D_comb_strict`): `T_ρ` is linear and maps bounded functions to
  `[-1,1]`-valued ones, and `D` is (strictly) concave on `[-1,1]`; for `ρ ≠ 0` and `f₁ ≠ f₂`, `T_ρ f₁ ≠ T_ρ f₂`
  (`T_injective`), which gives a point of strict inequality.
* `hull_ineq` by induction on the number of fractional points; `hull_strict` by one splitting step, using
  `hull_ineq` at the two endpoints and strict concavity.
-/

namespace Hull

/-- The fractional points of `f`: those `x` with `|f x| < 1`. -/
noncomputable def fracPts (f : (ι → Bool) → ℝ) : Finset (ι → Bool) :=
  Finset.univ.filter (fun x => |f x| < 1)

theorem mem_fracPts {f : (ι → Bool) → ℝ} {x : ι → Bool} : x ∈ fracPts f ↔ |f x| < 1 := by
  simp [fracPts]

/-- A bounded function without fractional points is Boolean. -/
theorem isBoolean_of_fracPts_eq_empty {f : (ι → Bool) → ℝ} (hf : IsBounded f) (h : fracPts f = ∅) :
    IsBoolean f := by
  intro x
  have hx : x ∉ fracPts f := by rw [h]; exact Finset.notMem_empty x
  rw [mem_fracPts, not_lt] at hx
  exact (abs_eq zero_le_one).mp (le_antisymm (hf x) hx)

/-- `Σ_x f x = 0` for balanced `f`. -/
theorem sum_eq_zero_of_E_eq_zero {f : (ι → Bool) → ℝ} (hbal : E f = 0) : ∑ x, f x = 0 := by
  unfold E at hbal
  rcases div_eq_zero_iff.mp hbal with h | h
  · exact h
  · exact absurd h (by positivity)

/-- Parity: a balanced bounded function on a nonempty cube cannot have exactly one fractional point. -/
theorem card_fracPts_ne_one [Nonempty ι] {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    (fracPts f).card ≠ 1 := by
  intro h1
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp h1
  have hx0f : |f x0| < 1 := mem_fracPts.mp (by rw [hx0]; exact Finset.mem_singleton_self x0)
  have hpm : ∀ z, z ≠ x0 → f z = 1 ∨ f z = -1 := by
    intro z hz
    have hz' : z ∉ fracPts f := by rw [hx0]; simpa using hz
    rw [mem_fracPts, not_lt] at hz'
    exact (abs_eq zero_le_one).mp (le_antisymm (hf z) hz')
  have hsum := sum_eq_zero_of_E_eq_zero hbal
  set s := (Finset.univ : Finset (ι → Bool)).erase x0 with hs_def
  -- every value off `x₀` is `2 [f z = 1] - 1`
  have hrest : ∑ z ∈ s, f z = ∑ z ∈ s, (2 * (if f z = 1 then (1 : ℝ) else 0) - 1) := by
    apply Finset.sum_congr rfl
    intro z hz
    rcases hpm z (Finset.ne_of_mem_erase hz) with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hrest
  have hcard : (s.card : ℝ) + 1 = 2 ^ Fintype.card ι := by
    have := Finset.card_erase_add_one (Finset.mem_univ x0) (s := (Finset.univ : Finset (ι → Bool)))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
    rw [hs_def]
    exact_mod_cast this
  have htot := Finset.add_sum_erase (Finset.univ : Finset (ι → Bool)) f (Finset.mem_univ x0)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [hm, pow_succ] at hcard
  set c := (s.filter (fun z => f z = 1)).card
  -- `f x₀ = 2^{m+1} - 1 - 2c` is an odd integer
  have key : f x0 = 2 * 2 ^ m - 1 - 2 * (c : ℝ) := by linarith
  rcases Nat.lt_or_ge c (2 ^ m) with hc | hc
  · have : (c : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).2
    linarith
  · have : (2 : ℝ) ^ m ≤ c := by exact_mod_cast hc
    have := (abs_lt.mp hx0f).1
    linarith

/-! ### The perturbation `f + t (1_x - 1_y)` -/

/-- The perturbation `f + t (1_x - 1_y)`. -/
noncomputable def pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) (z : ι → Bool) : ℝ :=
  f z + t * ((if z = x then 1 else 0) - (if z = y then 1 else 0))

omit [DecidableEq ι] in
theorem pert_x {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t x = f x + t := by
  simp [pert, hxy]

omit [DecidableEq ι] in
theorem pert_y {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t y = f y - t := by
  simp [pert, hxy.symm]
  ring

omit [DecidableEq ι] in
theorem pert_of_ne {f : (ι → Bool) → ℝ} {x y z : ι → Bool} (hzx : z ≠ x) (hzy : z ≠ y) (t : ℝ) :
    pert f x y t z = f z := by
  simp [pert, hzx, hzy]

theorem E_pert (f : (ι → Bool) → ℝ) (x y : ι → Bool) (t : ℝ) : E (pert f x y t) = E f := by
  unfold E pert
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

omit [DecidableEq ι] in
theorem isBounded_pert {f : (ι → Bool) → ℝ} (hf : IsBounded f) {x y : ι → Bool} (hxy : x ≠ y) {t : ℝ}
    (hx : |f x + t| ≤ 1) (hy : |f y - t| ≤ 1) : IsBounded (pert f x y t) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; rw [pert_x hxy]; exact hx
  by_cases hzy : z = y
  · subst hzy; rw [pert_y hxy]; exact hy
  rw [pert_of_ne hzx hzy]; exact hf z

theorem fracPts_pert_subset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) (t : ℝ) : fracPts (pert f x y t) ⊆ fracPts f := by
  intro z hz
  by_cases hzx : z = x
  · rw [hzx]; exact hx
  by_cases hzy : z = y
  · rw [hzy]; exact hy
  rw [mem_fracPts, pert_of_ne hzx hzy] at hz
  exact mem_fracPts.mpr hz

theorem fracPts_pert_ssubset {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) {t : ℝ} (h : ¬ |pert f x y t x| < 1 ∨ ¬ |pert f x y t y| < 1) :
    fracPts (pert f x y t) ⊂ fracPts f := by
  rw [Finset.ssubset_iff_of_subset (fracPts_pert_subset hx hy t)]
  rcases h with h | h
  · exact ⟨x, hx, fun hm => h (mem_fracPts.mp hm)⟩
  · exact ⟨y, hy, fun hm => h (mem_fracPts.mp hm)⟩

/-- A balanced bounded function with at least two fractional points is a proper convex combination of two
distinct balanced bounded functions with fewer fractional points. -/
theorem exists_split {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0)
    (h2 : 1 < (fracPts f).card) :
    ∃ f₁ f₂ : (ι → Bool) → ℝ, IsBounded f₁ ∧ E f₁ = 0 ∧ fracPts f₁ ⊂ fracPts f ∧
      IsBounded f₂ ∧ E f₂ = 0 ∧ fracPts f₂ ⊂ fracPts f ∧ f₁ ≠ f₂ ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ ∀ z, f z = a * f₁ z + b * f₂ z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hfx := abs_lt.mp (mem_fracPts.mp hx)
  have hfy := abs_lt.mp (mem_fracPts.mp hy)
  set tp := min (1 - f x) (1 + f y) with htp
  set tm := max (-1 - f x) (f y - 1) with htm
  have htp0 : 0 < tp := lt_min (by linarith) (by linarith)
  have htm0 : tm < 0 := max_lt (by linarith) (by linarith)
  have htp1 : tp ≤ 1 - f x := min_le_left _ _
  have htp2 : tp ≤ 1 + f y := min_le_right _ _
  have htm1 : -1 - f x ≤ tm := le_max_left _ _
  have htm2 : f y - 1 ≤ tm := le_max_right _ _
  refine ⟨pert f x y tm, pert f x y tp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases max_choice (-1 - f x) (f y - 1) with h | h
    · left; rw [← htm] at h; rw [h, show f x + (-1 - f x) = -1 by ring]; norm_num
    · right; rw [← htm] at h; rw [h, show f y - (f y - 1) = 1 by ring]; norm_num
  · exact isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [E_pert]; exact hbal
  · apply fracPts_pert_ssubset hx hy
    rw [pert_x hxy, pert_y hxy]
    rcases min_choice (1 - f x) (1 + f y) with h | h
    · left; rw [← htp] at h; rw [h, show f x + (1 - f x) = 1 by ring]; norm_num
    · right; rw [← htp] at h; rw [h, show f y - (1 + f y) = -1 by ring]; norm_num
  · intro heq
    have := congrFun heq x
    rw [pert_x hxy, pert_x hxy] at this
    linarith
  · have hd : 0 < tp - tm := by linarith
    refine ⟨tp / (tp - tm), -tm / (tp - tm), div_pos htp0 hd, div_pos (by linarith) hd, ?_, ?_⟩
    · field_simp
      ring
    · intro z
      have hab : tp / (tp - tm) + -tm / (tp - tm) = 1 := by field_simp; ring
      have hab0 : tp / (tp - tm) * tm + -tm / (tp - tm) * tp = 0 := by field_simp; ring
      simp only [pert]
      linear_combination (-f z) * hab -
        ((if z = x then (1 : ℝ) else 0) - (if z = y then (1 : ℝ) else 0)) * hab0

/-! ### Concavity of `g ↦ E D(T_ρ g)` on bounded functions -/

theorem T_comb (ρ : ℝ) (f₁ f₂ : (ι → Bool) → ℝ) (a b : ℝ) (x : ι → Bool) :
    T ρ (fun y => a * f₁ y + b * f₂ y) x = a * T ρ f₁ x + b * T ρ f₂ x := by
  rw [T_add, T_smul, T_smul]

theorem E_D_comb {ρ : ℝ} (hρ : |ρ| ≤ 1) {f₁ f₂ : (ι → Bool) → ℝ} (h₁ : IsBounded f₁)
    (h₂ : IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) ≤
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← E_smul, ← E_smul, ← E_add]
  apply E_mono
  intro x
  rw [T_comb]
  have hx1 : T ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₁ x)
  have hx2 : T ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_T_le_one hρ h₂ x)
  simpa only [smul_eq_mul] using D_strictConcaveOn.concaveOn.2 hx1 hx2 ha hb hab

theorem E_D_comb_strict {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (ι → Bool) → ℝ}
    (h₁ : IsBounded f₁) (h₂ : IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) <
      E (fun x => Spec.D (T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T ρ f₁ x ≠ T ρ f₂ x := by
    by_contra h
    exact hne (T_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (ι → Bool) → ℝ, IsBounded g → ∀ x, T ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (abs_T_le_one hρ hg x)
  rw [← E_smul, ← E_smul, ← E_add]
  refine E_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [T_comb]
    simpa only [smul_eq_mul] using
      D_strictConcaveOn.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [T_comb]
    simpa only [smul_eq_mul] using D_strictConcaveOn.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

/-! ### Induction on the number of fractional points -/

theorem ineq_aux [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x))) :
    ∀ n : ℕ, ∀ f : (ι → Bool) → ℝ, IsBounded f → E f = 0 → (fracPts f).card ≤ n →
      Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))) hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (fracPts f).card ≤ 1
    · have h0 : (fracPts f).card = 0 := by
        have := card_fracPts_ne_one hf hbal
        omega
      exact hBool f (isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, hf₁, hb₁, hs₁, hf₂, hb₂, hs₂, -, a, b, ha, hb, hab, hcomb⟩ :=
        exists_split hf hbal h1
      have e₁ := ih f₁ hf₁ hb₁ (by have := Finset.card_lt_card hs₁; omega)
      have e₂ := ih f₂ hf₂ hb₂ (by have := Finset.card_lt_card hs₂; omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
        _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_D_comb hρ hf₁ hf₂ ha.le hb.le hab

end Hull

/-- (C) Lemma `hull`, inequality: a lower bound `D(|ρ|)` for all balanced Boolean inputs extends to balanced
bounded inputs (nonempty index type, `|ρ| ≤ 1`). -/
theorem hull_ineq [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) :
    Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ f x)) :=
  Hull.ineq_aux hρ hBool _ f hf hbal le_rfl

/-- (C) Lemma `hull`, strictness: for `ρ ≠ 0`, a non-Boolean balanced bounded input is strictly above the
bound. -/
theorem hull_strict [Nonempty ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (ι → Bool) → ℝ, IsBoolean g → E g = 0 → Spec.D |ρ| ≤ E (fun x => Spec.D (T ρ g x)))
    {f : (ι → Bool) → ℝ} (hf : IsBounded f) (hbal : E f = 0) (hnb : ¬ IsBoolean f) :
    Spec.D |ρ| < E (fun x => Spec.D (T ρ f x)) := by
  have h1 : 1 < (Hull.fracPts f).card := by
    have hne : (Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (Hull.isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0))
    have := Hull.card_fracPts_ne_one hf hbal
    omega
  obtain ⟨f₁, f₂, hf₁, hb₁, -, hf₂, hb₂, -, hne, a, b, ha, hb, hab, hcomb⟩ :=
    Hull.exists_split hf hbal h1
  have e₁ := hull_ineq hρ hBool hf₁ hb₁
  have e₂ := hull_ineq hρ hBool hf₂ hb₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [hfeq]
  calc Spec.D |ρ| = a * Spec.D |ρ| + b * Spec.D |ρ| := by rw [← add_mul, hab, one_mul]
    _ ≤ a * E (fun x => Spec.D (T ρ f₁ x)) + b * E (fun x => Spec.D (T ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := Hull.E_D_comb_strict hρ hρ0 hf₁ hf₂ hne ha hb hab

end QStab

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
# `YuHalf.Cert.Check2Eval`: Check 2 Pure-Core Verifier (Theorem 5.1 Two-Point Inequality)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` only — zero Mathlib imports).
Implements the exact region-by-region domain partition and positivity evaluators for Check 2
across all 19 bands (`refs/adel_090_1_gm/cert_yu_gm_arb.py`, lines 766–1460):
* **Region 1 (`checkReg1`)**: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256`.
* **Region 2 (`checkReg2Leaf`)**: Polar quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` (`r ∈ [0, 1]`, `t₀ ∈ [0, 1/8]`).
* **Region 3a/3b (`checkReg3aSmoothLeaf`, `checkReg3aQuadLeaf`, `checkReg3bQuadLeaf`)**:
  Top-left strip `p₀ ∈ [0, 1/2]`, `p₁ ∈ [255/256, 1]`.
* **Region 3c (`checkReg3cLeaf`)**: Top-right strip `p₀ ∈ [1/2, 63/64]`, `p₁ ∈ [255/256, 1]`.
* **Region 4a (`checkReg4aLeaf`)**: `(m, z)` zero-division-by-`z` diagonal strip (5 root boxes).
* **Region 4b (`checkReg4bLeaf`)**: Strictly off-diagonal compact body (3 root boxes).
-/

namespace YuHalf.Cert.Check2Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-- Algebraic binary witness tree for 3D box `[a0, b0] × [a1, b1] × [a2, b2]`:
* `lf tag`: verify leaf box with method tag `0..3`
* `spX l r`: bisect coordinate 0 at `B.midPt a0 b0`
* `spY l r`: bisect coordinate 1 at `B.midPt a1 b1`
* `spZ l r`: bisect coordinate 2 at `B.midPt a2 b2`. -/
inductive C2Tree where
  | lf  : Nat → C2Tree
  | spX : C2Tree → C2Tree → C2Tree
  | spY : C2Tree → C2Tree → C2Tree
  | spZ : C2Tree → C2Tree → C2Tree
  deriving Repr, DecidableEq

/-- Replay a `C2Tree` over `[a0, b0] × [a1, b1] × [a2, b2]` with lambda-free `band` short-circuiting. -/
def evalC2Tree (leafFn : B → B → B → B → B → B → Nat → Bool)
    (a0 b0 a1 b1 a2 b2 : B) : C2Tree → Bool
  | .lf tag => leafFn a0 b0 a1 b1 a2 b2 tag
  | .spX l r =>
    let m0 := B.midPt a0 b0
    band (evalC2Tree leafFn a0 m0 a1 b1 a2 b2 l) (evalC2Tree leafFn m0 b0 a1 b1 a2 b2 r)
  | .spY l r =>
    let m1 := B.midPt a1 b1
    band (evalC2Tree leafFn a0 b0 a1 m1 a2 b2 l) (evalC2Tree leafFn a0 b0 m1 b1 a2 b2 r)
  | .spZ l r =>
    let m2 := B.midPt a2 b2
    band (evalC2Tree leafFn a0 b0 a1 b1 a2 m2 l) (evalC2Tree leafFn a0 b0 a1 b1 m2 b2 r)

/-- Compositional `Prop` certificate that `[a0, b0] × [a1, b1] × [a2, b2]` is covered by `leafFn`-verified leaves.
Allows large trees to be split into small (`≤ 128`-leaf) `decide +kernel` subtree lemmas with zero `.olean` data bloat! -/
inductive C2Cover (leafFn : B → B → B → B → B → B → Nat → Bool) :
    B → B → B → B → B → B → Prop where
  | tree {a0 b0 a1 b1 a2 b2 : B} (t : C2Tree)
      (h : evalC2Tree leafFn a0 b0 a1 b1 a2 b2 t = true) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spX {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 (B.midPt a0 b0) a1 b1 a2 b2)
      (hR : C2Cover leafFn (B.midPt a0 b0) b0 a1 b1 a2 b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spY {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 b0 a1 (B.midPt a1 b1) a2 b2)
      (hR : C2Cover leafFn a0 b0 (B.midPt a1 b1) b1 a2 b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2
  | spZ {a0 b0 a1 b1 a2 b2 : B}
      (hL : C2Cover leafFn a0 b0 a1 b1 a2 (B.midPt a2 b2))
      (hR : C2Cover leafFn a0 b0 a1 b1 (B.midPt a2 b2) b2) :
      C2Cover leafFn a0 b0 a1 b1 a2 b2

/-! ## Global Check 2 Domain Constants & Precomputed Corner Enclosures -/

def delta0   : B := B.ofRat 1 256
def t1Corner : B := B.ofRat 1 16
def delta1   : B := B.ofRat 1 256
def pQuad    : B := B.ofRat 63 64
def tQuad    : B := B.ofRat 1 8
def pMid     : B := B.half

def cD0      : CornerConsts := precomputeCornerConsts t1Corner 8
def cT0Small : CornerConsts := precomputeCornerConsts (B.ofRat 1 64) 4
def cHalf    : CornerConsts :=
  precomputeCornerConsts (B.add (B.div B.one (B.sqrt B.two)) (B.ofRat 1 1000)).upperBall 16

/-- Pre-evaluated `CornerConsts` literals (verified equal to `cD0`, `cT0Small`, `cHalf` by `decide +kernel`),
preventing Lean's kernel WHNF from re-running 4–16 Taylor jet loops at every leaf! -/
def fastCD0 : CornerConsts :=
  { w0Lo   := ⟨6277101735386680763835789423340518148329505747590628870104, 8047090806471791980454942486, true⟩
    w0Hi   := ⟨6277101735386680763835789423419519805267240171711761990994, 7997364242541342444269814885, true⟩
    phi1Hi := ⟨6277101735386680763835789423638884367336078646346606571090, 7960991468612570037706097499, true⟩
    psiHi  := ⟨6277101735386680763835789423496411446332406975166102449538, 3982905399907132432498857120, true⟩
    cgHi   := ⟨6277101735386680763835789423300240147241167840978619198840, 290058921371855868885876931, true⟩
    cqLo   := ⟨6277101735386680763835789423276960069186240575374705020182, 898904287716508090025823773, true⟩ }

def fastCT0Small : CornerConsts :=
  { w0Lo   := ⟨6277101735386680763835789423401807012171354781239633422562, 3974823983966269031075859601, true⟩
    w0Hi   := ⟨6277101735386680763835789423423254754843880516353631442945, 3964068516587640796346638969, true⟩
    phi1Hi := ⟨6277101735386680763835789423642662832585969433660253153665, 3977402193099124179780095808, true⟩
    psiHi  := ⟨6277101735386680763835789423498304282546114305501969583997, 1996777943308950555319713980, true⟩
    cgHi   := ⟨6277101735386680763835789423300379985106788948656545545889, 143938557624946442636561086, true⟩
    cqLo   := ⟨6277101735386680763835789423284075493594191669641694783435, 431895202340009284074680980, true⟩ }

def fastCHalf : CornerConsts :=
  { w0Lo   := ⟨6277101735386680763835789423262979866857185312606805617654, 48744271970248565561123068280, true⟩
    w0Hi   := ⟨6277101735386680763835789423396154284609413838975873096924, 56090995757680452136471735832, true⟩
    phi1Hi := ⟨6277101735386680763835789423606824295499155430053347671556, 45586836747568473318659599109, true⟩
    psiHi  := ⟨6277101735386680763835789423480269511740360279186710739205, 22092851013437888622253876069, true⟩
    cgHi   := ⟨6277101735386680763835789423299023467573870453388238511646, 1762210601860887063514894398, true⟩
    cqLo   := ⟨6277101735386680763835789423253226358489085161559326984922, 15585319917564671725334272517, true⟩ }

theorem fastCD0_eq      : fastCD0 = cD0           := by decide +kernel
theorem fastCT0Small_eq : fastCT0Small = cT0Small := by decide +kernel
theorem fastCHalf_eq    : fastCHalf = cHalf       := by decide +kernel

/-! ## Region 1: Corner `0 ≤ p₀ ≤ p₁ ≤ 1/256` -/

def checkReg1 (al mu : B) : Bool :=
  let num := B.mul (B.mul (B.mul B.two fastCD0.w0Lo) (B.mul al (B.sq cL)))
               (B.sub fourL (B.mul t1Corner fastCD0.psiHi))
  let lb00 := B.div (B.div num (B.sq fastCD0.phi1Hi)) t1Corner
  B.lt mu lb00

/-! ## Region 2: Polar Quadrant `63/64 ≤ p₀ ≤ p₁ ≤ 1` (`r ∈ [0, 1]`, `t₀ ∈ [0, 1/8]`) -/

def checkReg2Leaf (al mu lam c11Amgm r0 r1 t0a t0b dlS dhS : B) (tag : Nat) : Bool :=
  let kloS := KOdeArb dlS
  if tag == 0 || tag == 1 then
    if B.le t0b (B.ofRat 1 64) then
      let r := B.hull r0 r1
      let t0 := B.hull t0a t0b
      let kd := KdRArb r dhS
      let onePlusR := B.add B.one r
      let oneMinusR := B.sub B.one r
      let oneMinusR2 := B.sub B.one (B.sq r)
      let lamBRaw :=
        if B.exactEq dlS B.zero then B.zero
        else
          B.sub
            (B.mul (B.mul (B.mul lam dlS) (B.sub B.one dlS))
              (B.mul (B.sq oneMinusR2) kd))
            (B.div
              (B.mul (B.mul (B.mul lam fastCT0Small.w0Hi) (B.mul dhS (B.sq t0)))
                (B.mul onePlusR (B.sq oneMinusR)))
              B.four)
      let lamB := if B.nonneg lamBRaw then lamBRaw else B.zero
      let shFac := B.sub B.one (B.mul (B.mul (B.div fastCT0Small.cqLo B.two) t0) onePlusR)
      let dFac1 := B.sub (B.mul (B.mul B.four (B.sq onePlusR)) kd)
        (B.div (B.mul (B.mul fastCT0Small.w0Hi (B.sq t0)) onePlusR) (B.sub B.one dhS))
      let alLin := B.add (B.mul al r) (B.sub B.one al)
      let cgFac := B.sub B.one (B.mul fastCT0Small.cgHi t0)
      if tag == 0 then
        let sFac1 := B.add (B.mul alLin cgFac) lamB
        let lb := B.div (B.mul (B.mul kloS (B.sq cL)) (B.mul dFac1 sFac1)) (B.sq shFac)
        band (B.pos shFac) (band (B.nonneg dFac1) (B.lt mu lb))
      else
        if B.pos r0 then
          let qHi := B.div (B.mul (B.mul dhS (B.sub B.one dhS))
            (B.sq (B.sub B.one (B.sq r0)))) (B.sq r0)
          let sq1q := B.sqrt (B.add B.one qHi)
          let f1 := B.div (B.add B.one sq1q) B.two
          let f2 := B.div (B.add B.one (B.sqrt (B.add B.one (B.div (B.sub sq1q B.one) B.two)))) B.two
          let prodLo := B.div B.one (B.mul f1 f2)
          let remD := B.div (B.mul (B.mul (B.mul fastCT0Small.w0Hi (B.sq t0)) onePlusR) alLin)
            (B.sub B.one dhS)
          let num2 := B.add (B.sub (B.mul (B.mul prodLo c11Amgm) cgFac) remD) (B.mul dFac1 lamB)
          let lb2 := B.div (B.mul (B.mul kloS (B.sq cL)) num2) (B.sq shFac)
          band (B.pos shFac) (band (B.nonneg dFac1) (B.lt mu lb2))
        else
          false
    else
      false
  else if tag == 2 then
    if band (B.pos t0a) (B.le t0b tQuad) then
      let r := B.hull r0 r1
      let kd := KdRArb r dhS
      let p0Iv := B.hull (B.sub B.one (B.sq t0b)) (B.sub B.one (B.sq t0a))
      let p1Iv := B.hull (B.sub B.one (B.sq (B.mul r1 t0b))) (B.sub B.one (B.sq (B.mul r0 t0a)))
      let kdPq := KdAbArb p0Iv p1Iv dhS
      let twIv := B.hull (B.mul r0 t0a) t0b
      let (pj0, pj1, pj2) := psiJet twIv
      let w0w := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twIv) pj1))
        (B.mul (B.sq twIv) pj2)) B.four
      let w0wHi := w0w.upperBall
      let rem1 := (B.div (B.mul w0wHi (B.sq t0b))
        (B.mul (B.sub B.one dhS) (B.add B.one r0))).upperBall
      let remUse :=
        if B.pos r0 then
          B.min rem1 (B.div (B.mul (B.mul t0b (B.sq t0b)) w0wHi)
            (B.mul B.two (B.mul r0 t0a))).upperBall
        else
          rem1
      let t0a3 := B.mul t0a (B.sq t0a)
      let dPol := B.sub (B.add (B.mul B.four kd.lowerBall) (B.mul (B.mul B.four t0a3) kdPq.lowerBall)) remUse
      if B.pos dPol then
        let gRtLo := (gtildeVal (B.mul r1 t0b)).lowerBall
        let gTLo := (gtildeVal t0b).lowerBall
        let sPol := B.add (B.mul (B.mul al r0) gRtLo) (B.mul (B.sub B.one al) gTLo)
        let lamPol :=
          if B.exactEq dlS B.zero then B.zero
          else
            B.mul (B.mul (B.mul lam dlS) (B.sub B.one dlS))
              (B.mul (B.sq (B.sub B.one (B.sq r1))) dPol)
        let denSqrt := B.add (B.sqrt (B.sub B.one (B.sq t0a)))
          (B.sqrt (B.sub B.one (B.sq (B.mul r0 t0a))))
        let shPolHi := B.add
          (B.sub (B.div B.one (B.mul cL (B.add B.one r0))) (B.div t0a (B.mul cL denSqrt)))
          (B.mul t0b (B.sub B.one (B.div (GDerivPt (B.sq t0b)).lowerBall fourL)))
        let lbB := B.div (B.mul (B.mul (B.div kloS B.four) dPol) (B.add sPol lamPol)) (B.sq shPolHi)
        band (B.pos shPolHi) (B.lt mu lbB)
      else
        false
    else
      false
  else
    false

/-! ## Region 3a Smooth (`d_lo ≥ 0.005`): Centered Form on `(s₀, s_v, d)` -/

def checkReg3aSmoothLeaf (al mu lam s0a s0b sva svb da db : B) (_tag : Nat) : Bool :=
  let s0Lo := s0a.lowerBall
  let s0Hi := s0b.upperBall
  let svLo := sva.lowerBall
  let svHi := svb.upperBall
  let daLo := da.lowerBall
  let dbHi := db.upperBall
  let s0m := B.midPt s0Lo s0Hi
  let svm := B.midPt svLo svHi
  let dm  := B.midPt daLo dbHi
  let hs0 := B.max (B.sub s0Hi s0m).upperBall (B.sub s0m s0Lo).upperBall
  let hsv := B.max (B.sub svHi svm).upperBall (B.sub svm svLo).upperBall
  let hd  := B.max (B.sub dbHi dm).upperBall (B.sub dm daLo).upperBall
  let p0m := B.sq s0m
  let p1m := B.sub B.one (B.sq svm)
  let zm  := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let dmVal := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dm zm)))
    (GArb (B.sub p1m (B.mul dm zm)))) g0m) g1m) B.two
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let sm  := sArb dm
  let pmVal := B.sub (B.mul dmVal (B.add spm (B.mul lam dmVal)))
    (B.mul mu (B.mul (B.sq sm) (B.sq shm)))
  let p0a := (B.sq s0Lo).lowerBall
  let p0b := (B.sq s0Hi).upperBall
  let va  := (B.sq svLo).lowerBall
  let vb  := (B.sq svHi).upperBall
  let p1a := (B.sub B.one vb).lowerBall
  let p1b := (B.sub B.one va).upperBall
  let zLoPt := B.sub p1a p0b
  let zHiPt := B.sub p1b p0a
  let dLoVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul daLo zLoPt)))
    (GArb (B.sub p1a (B.mul daLo zLoPt)))) (GArb p0b)) (GArb p1a)) B.two).lowerBall
  let dHiVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dbHi zHiPt)))
    (GArb (B.sub p1b (B.mul dbHi zHiPt)))) (GArb p0a)) (GArb p1b)) B.two).upperBall
  if band (B.pos pmVal) (band (B.pos dLoVal) (B.lt p0b p1a)) then
    let s0Iv := B.hull s0Lo s0Hi
    let svIv := B.hull svLo svHi
    let dIv  := B.hull daLo dbHi
    let dBigIv := B.hull dLoVal dHiVal
    let pdLo := (B.add (B.mul (B.sub B.one daLo) p0a) (B.mul daLo p1a)).lowerBall
    let pdHi := (B.add (B.mul (B.sub B.one dbHi) p0b) (B.mul dbHi p1b)).upperBall
    let p1dLo := (B.add (B.mul dbHi p0a) (B.mul (B.sub B.one dbHi) p1a)).lowerBall
    let p1dHi := (B.add (B.mul daLo p0b) (B.mul (B.sub B.one daLo) p1b)).upperBall
    if band (B.pos pdLo) (B.lt p1dHi B.one) then
      let gpPd  := GDerivSafe pdLo pdHi
      let gpP1d := GDerivSafe p1dLo p1dHi
      let gp0   := GDerivSafe p0a p0b
      let gpv   := GDerivSafe va vb
      let dg0Ds0 := B.mul (B.mul B.two s0Iv) gp0
      let dg1Dsv := B.sub (B.mul B.four (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq svIv))))))
        (B.mul (B.mul B.two svIv) gpv)
      let dDDs0 := B.mul s0Iv (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0)
      let dDDsv := B.sub (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv) gpP1d)))
        (B.div dg1Dsv B.two)
      let zIv := B.hull zLoPt zHiPt
      let dDDd := B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two
      let dSpDs0 := B.mul (B.sub B.one al) dg0Ds0
      let dSpDsv := B.mul al dg1Dsv
      let dshDs0 := B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL))
      let dshDsv := B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL)
      let g0Iv := GValEncl p0a p0b
      let g1Iv := GValEncl p1a p1b
      let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
      let shIv := shEnclNonneg p0a p0b p1a p1b
      let sIv  := B.hull (sArb daLo).lowerBall (sArb dbHi).upperBall
      let sPrimeIv := B.sub (B.div B.one (B.sqrt dIv)) (B.div B.one (B.sqrt (B.sub B.one dIv)))
      let dtFac := B.add spIv (B.mul (B.mul B.two lam) dBigIv)
      let twoMuS2Sh := B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv)
      let dPDs0 := B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0)) (B.mul twoMuS2Sh dshDs0)
      let dPDsv := B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv)) (B.mul twoMuS2Sh dshDsv)
      let dPDd  := B.sub (B.mul dtFac dDDd)
        (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv)))
      let rad := B.add (B.mul dPDs0.absMax hs0) (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax hd))
      let pLo := B.sub pmVal.lowerBall rad
      B.pos pLo
    else
      false
  else
    false

/-! ## Region 3a/3b Quad (`d_lo < 0.005`): Quadratic Enclosures in `√d` and `√(1 - p₁)` -/

def checkReg3aQuadLeaf (al mu lam p0a p0b ta tb dlS dhS : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.lt delta1 (B.mul ta dlS)
  else if tag == 1 then
    let dhEff := if B.pos ta then (B.min dhS (B.div delta1 ta).upperBall).upperBall else dhS
    if B.lt dhEff dlS then
      true
    else
      let vLo := B.mul ta dlS
      let vHiRaw := B.mul tb dhEff
      let vHi := if B.lt delta1 vHiRaw then delta1 else vHiRaw
      if B.lt delta1 vLo then
        true
      else
        let p1Lo := B.sub B.one vHi
        let p1Hi := B.sub B.one vLo
        let zLo := B.sub p1Lo p0b
        let zHi := B.sub p1Hi p0a
        let sdLo := B.sqrtNonneg dlS
        let sdHi := B.sqrtNonneg dhEff
        let z0Lo := B.sub B.one p0b
        let aD := B.div (B.mul B.two z0Lo) (B.add (B.sqrt (B.add tb z0Lo)) (B.sqrtNonneg tb))
        let gpLo := (GDerivPt (B.add p0b (B.mul dhEff zHi))).lowerBall
        let cSqrtHi := (B.div B.four (B.add (B.sqrt p1Lo)
          (B.sqrt (B.sub p1Lo (B.mul dhEff zHi))))).upperBall
        let bD := B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo))
          (B.div (B.mul tb sdHi) (B.sqrt (B.add ta zLo)))
        let g0Lo := (GValEncl p0a p0b).lowerBall
        let g0OverSd := if band (B.pos g0Lo) (B.pos sdHi) then B.div g0Lo sdHi else B.zero
        let aS := B.add (B.mul (B.mul B.four al) (B.sqrtNonneg ta)) (B.mul (B.sub B.one al) g0OverSd)
        let bS := B.mul (B.mul B.four al) (B.mul fastCD0.cgHi ta)
        let aSh := B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL))
        let bShRaw := B.mul (B.div (B.sqrtNonneg ta) cL)
          (B.sub B.one (B.mul fastCD0.cgHi (B.sqrtNonneg vHi)))
        let bSh := if B.nonneg bShRaw then bShRaw else B.zero
        let ds2Lo := dOverS2Arb dlS
        let okPos :=
          band (B.nonneg bD)
            (band (B.pos (B.sub aD (B.mul bD sdHi)))
              (band (B.nonneg (B.sub aS (B.mul bS sdHi)))
                (B.pos (B.sub aSh (B.mul bSh sdHi)))))
        let aT := B.add aS (B.mul lam aD)
        let bT := B.add bS (B.mul lam bD)
        let q0 := B.sub (B.mul ds2Lo (B.mul aD aT)) (B.mul mu (B.sq aSh))
        let q1 := B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bT) (B.mul bD aT))))
          (B.mul (B.mul B.two mu) (B.mul aSh bSh))
        let q2 := B.sub (B.mul ds2Lo (B.mul bD bT)) (B.mul mu (B.sq bSh))
        let pMin := quadMinInterval q0 q1 q2 sdLo sdHi
        band okPos (B.pos pMin)
  else
    false

def checkReg3bQuadLeaf (al mu p0a p0b va vb dLo dHi : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.lt vb (B.mul (B.ofInt 1024) dLo)
  else if tag == 1 then
    let sratHi := B.ofRat 1 1024
    let ds2Lo := dOverS2Arb dLo
    let p1Lo := B.sub B.one vb
    let p1Hi := B.sub B.one va
    let zHi := B.sub p1Hi p0a
    let svLo := B.sqrtNonneg va
    let svHi := B.sqrtNonneg vb
    let z0Lo := B.sub B.one p0b
    let aD := B.div (B.mul B.two z0Lo)
      (B.add (B.sqrt (B.add B.one (B.mul sratHi z0Lo))) B.one)
    let gpLo := (GDerivPt (B.add p0b (B.mul dHi zHi))).lowerBall
    let cSqrtHi := (B.div B.four (B.add (B.sqrt p1Lo)
      (B.sqrt (B.sub p1Lo (B.mul dHi zHi))))).upperBall
    let bD := B.add (B.mul (B.div zHi B.two) (B.sub (B.add fourL cSqrtHi) gpLo)) svHi
    let g0Lo := (GValEncl p0a p0b).lowerBall
    let g0OverSv := if band (B.pos g0Lo) (B.pos svHi) then B.div g0Lo svHi else B.zero
    let aS := B.add (B.mul B.four al) (B.mul (B.sub B.one al) g0OverSv)
    let bS := B.mul (B.mul B.four al) fastCD0.cgHi
    let aSh := B.sub B.one (B.sub p0a (B.div (GArb p0a) fourL))
    let bShRaw := B.mul (B.div B.one cL) (B.sub B.one (B.mul fastCD0.cgHi svHi))
    let bSh := if B.nonneg bShRaw then bShRaw else B.zero
    let okPos :=
      band (B.nonneg bD)
        (band (B.pos (B.sub aD (B.mul bD svHi)))
          (band (B.nonneg (B.sub aS (B.mul bS svHi)))
            (B.pos (B.sub aSh (B.mul bSh svHi)))))
    let q0 := B.sub (B.mul ds2Lo (B.mul aD aS)) (B.mul mu (B.sq aSh))
    let q1 := B.add (B.neg (B.mul ds2Lo (B.add (B.mul aD bS) (B.mul bD aS))))
      (B.mul (B.mul B.two mu) (B.mul aSh bSh))
    let q2 := B.sub (B.mul ds2Lo (B.mul bD bS)) (B.mul mu (B.sq bSh))
    let pMin := quadMinInterval q0 q1 q2 svLo svHi
    band okPos (B.pos pMin)
  else
    false

/-! ## Region 3c: Top-Right Strip `p₀ ∈ [1/2, 63/64]`, `p₁ ∈ [255/256, 1]` -/

def checkReg3cLeaf (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  if tag == 0 then
    if band (B.pos dlB) (B.lt p0b p1a) then
      let zPt := B.sub p1a p0b
      let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
        (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
      let dOverD := B.div dHiPt.lowerBall dhB
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoC := B.mul dlB dOverD
      let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
      let lbDir := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
        (B.add spLo (B.mul lam dLoC))) (B.sq shHi)
      band (B.pos dOverD) (band (B.pos shHi) (B.lt mu lbDir))
    else
      false
  else if tag == 1 then
    if B.lt p0b p1a then
      let uLo := B.sub B.one p0b
      let uHi := B.sub B.one p0a
      let vLo := B.sub B.one p1b
      let vHi := B.sub B.one p1a
      let kdUv := KdAbArb (B.hull vLo vHi) (B.hull uLo uHi) dhB
      let kdPq := KdAbArb (B.hull p0a p0b) (B.hull p1a p1b) dhB
      let dOverDz2 := B.sub (B.add (B.mul B.four kdUv.lowerBall) (B.mul B.four kdPq.lowerBall))
        (B.div fastCHalf.w0Hi (B.mul (B.sub B.one dhB) (B.add (B.sqrtNonneg uLo) (B.sqrtNonneg vLo))))
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoC :=
        if B.exactEq dlB B.zero then B.zero
        else B.mul (B.mul dlB (B.sub B.one dlB)) (B.mul (B.sq (B.sub p1a p0b)) dOverDz2)
      let shZ1 := (B.div (shEnclNonneg p0a p0b p1a p1b).upperBall (B.sub p1a p0b)).upperBall
      let shZ2 := (B.add
        (B.sub (B.div B.one (B.mul cL (B.add (B.sqrtNonneg uLo) (B.sqrtNonneg vLo))))
               (B.div B.one (B.mul cL (B.add (B.sqrtNonneg p0b) (B.sqrtNonneg p1b)))))
        (B.sub B.one (B.div (GDerivPt uHi).lowerBall fourL))).upperBall
      let shZ := B.min shZ1 shZ2
      let lbK := B.div (B.mul (B.mul (B.div (KOdeArb dlB) B.four) dOverDz2)
        (B.add spLo (B.mul lam dLoC))) (B.sq shZ)
      band (B.pos dOverDz2) (band (B.pos shZ) (B.lt mu lbK))
    else
      false
  else
    false

/-! ## Region 4a: `(m, z)` Diagonal Strip -/

def checkReg4aLeaf (al mu ma mb za zb dlB dhB : B) (tag : Nat) : Bool :=
  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  let hm := B.max (B.sub mb mm) (B.sub mm ma)
  let hz := B.max (B.sub zb zm) (B.sub zm za)
  let p0Lo := B.sub ma (B.div zb B.two)
  let p0Hi := B.sub mb (B.div za B.two)
  let p1Lo := B.add ma (B.div za B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let wIv  := B.hull p0Lo p1Hi
  if band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) then
    if tag == 0 then
      let p0m := B.sub mm (B.div zm B.two)
      let p1m := B.add mm (B.div zm B.two)
      let g0m := GArb p0m
      let g1m := GArb p1m
      let fzm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
        (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul (B.mul B.two dhB) (B.sq zm))
      let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
      let shzm := B.div (B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))) zm
      let ds2LoB := dOverS2Arb dlB
      let qm := B.sub (B.mul ds2LoB (B.mul fzm spm)) (B.mul mu (B.sq shzm))
      if B.pos qm then
        let tw := GTaylor4 wIv
        let gppIv := B.mul B.two tw.c2
        let g3Iv  := B.mul B.six tw.c3
        let g4Abs := (B.mul (B.ofInt 24) tw.c4).absMax
        let g3Abs := g3Iv.absMax
        let negGppHalf := B.div (B.neg gppIv) B.two
        let fzIv := B.hull (B.mul (B.sub B.one dhB) negGppHalf) negGppHalf
        let gpW  := GDerivSafe p0Lo p1Hi
        let shzIv := B.sub B.one (B.div gpW fourL)
        let spIv := B.add (B.mul al (GValEncl p1Lo p1Hi))
          (B.mul (B.sub B.one al) (GValEncl p0Lo p0Hi))
        let negG3Half := B.div (B.neg g3Iv) B.two
        let dFzDm := B.hull (B.mul (B.sub B.one dhB) negG3Half) negG3Half
        let dFzDzRad := B.mul (B.div zb (B.ofInt 24)) g4Abs
        let dFzDz := B.hull (B.neg dFzDzRad) dFzDzRad
        let dShzDm := B.div (B.neg gppIv) fourL
        let dShzDzRad := B.mul (B.div zb (B.mul (B.ofInt 48) cL)) g3Abs
        let dShzDz := B.hull (B.neg dShzDzRad) dShzDzRad
        let gp0 := GDerivSafe p0Lo p0Hi
        let gp1 := GDerivSafe p1Lo p1Hi
        let dSpDm := B.add (B.mul al gp1) (B.mul (B.sub B.one al) gp0)
        let dSpDz := B.div (B.sub (B.mul al gp1) (B.mul (B.sub B.one al) gp0)) B.two
        let dQDm := B.sub (B.mul ds2LoB (B.add (B.mul dFzDm spIv) (B.mul fzIv dSpDm)))
          (B.mul (B.mul B.two mu) (B.mul shzIv dShzDm))
        let dQDz := B.sub (B.mul ds2LoB (B.add (B.mul dFzDz spIv) (B.mul fzIv dSpDz)))
          (B.mul (B.mul B.two mu) (B.mul shzIv dShzDz))
        let rad := B.add (B.mul dQDm.absMax hm) (B.mul dQDz.absMax hz)
        B.pos (B.sub qm.lowerBall rad)
      else
        false
    else if tag == 1 then
      let m20 :=
        if B.le p1Hi (B.ofRat 1 16) then
          let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
          let (pj0, pj1, pj2) := psiJet twS
          let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
            (B.mul (B.sq twS) pj2)) B.four
          B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
        else
          B.div (B.neg (GJet wIv).2.2).lowerBall B.two
      let sh0 := B.sub B.one (B.div (GDerivPt p1Hi).lowerBall fourL)
      let gWLo := (GValEncl p0Lo p1Hi).lowerBall
      let lb0 := B.div (B.mul (B.div (KOdeArb dlB) B.four) (B.mul m20 gWLo)) (B.sq sh0)
      band (B.pos m20) (band (B.pos sh0) (band (B.pos gWLo) (B.lt mu lb0)))
    else
      false
  else
    false

/-! ## Region 4b: Strictly Off-Diagonal Compact Body -/

def checkReg4bLeaf (al mu lam p0a p0b p1a p1b dlB dhB : B) (tag : Nat) : Bool :=
  if tag == 0 then
    B.le p1b p0a
  else if tag == 1 then
    let zMaxBox := B.sub p1b p0a
    let mMinBox := B.div (B.add p0a p1a) B.two
    let mMaxBox := B.div (B.add p0b p1b) B.two
    let inMid := band (B.le (B.ofRat 1 8) mMinBox)
      (band (B.le mMaxBox (B.ofRat 7 8)) (B.le zMaxBox (B.ofRat 1 16)))
    let inHi := band (B.le (B.ofRat 1 32) mMinBox)
      (band (B.le mMaxBox (B.ofRat 31 32)) (B.le zMaxBox (B.ofRat 1 128)))
    let inSm := band (B.le (B.ofRat 3 1024) mMinBox)
      (band (B.le mMaxBox (B.ofRat 1009 1024)) (B.le zMaxBox (B.ofRat 1 512)))
    bor inMid (bor inHi inSm)
  else if tag == 2 then
    if band (B.lt p0b p1a) (band (B.nonneg p0a) (band (B.le p1b B.one) (B.pos dhB))) then
      let zPt := B.sub p1a p0b
      let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
        (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
      let dOverD := B.div dHiPt.lowerBall dhB
      let g0Lo := (GValEncl p0a p0b).lowerBall
      let g1Lo := (GValEncl p1a p1b).lowerBall
      let spLo := B.add (B.mul al g1Lo) (B.mul (B.sub B.one al) g0Lo)
      let dLoVal := bsel (B.exactEq dlB B.zero) B.zero (B.mul dlB dOverD)
      let shHi := (shEnclNonneg p0a p0b p1a p1b).upperBall
      let lbOff := B.div (B.mul (B.mul (dOverS2Arb dlB) dOverD)
        (B.add spLo (B.mul lam dLoVal))) (B.sq shHi)
      band (B.pos dOverD) (band (B.pos shHi) (B.lt mu lbOff))
    else
      false
  else if tag == 3 then
    if band (B.lt p0b p1a) (band (B.pos p0a) (band (B.lt p1b B.one) (B.pos dhB))) then
      let p0m := B.midPt p0a p0b
      let p1m := B.midPt p1a p1b
      let h0 := B.max (B.sub p0b p0m) (B.sub p0m p0a)
      let h1 := B.max (B.sub p1b p1m) (B.sub p1m p1a)
      let zm := B.sub p1m p0m
      let g0m := GArb p0m
      let g1m := GArb p1m
      let fm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
        (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul B.two dhB)
      let cLam := bsel (B.exactEq dlB B.zero) B.zero (B.mul lam dlB)
      let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
      let tm  := B.add spm (B.mul cLam fm)
      let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
      let ds2LoB := dOverS2Arb dlB
      let pm := B.sub (B.mul ds2LoB (B.mul fm tm)) (B.mul mu (B.sq shm))
      if B.pos pm then
        let zPt := B.sub p1a p0b
        let dHiPt := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul dhB zPt)))
          (GArb (B.sub p1a (B.mul dhB zPt)))) (GArb p0b)) (GArb p1a)) B.two
        let dOverD := B.div dHiPt.lowerBall dhB
        let zHiB := B.sub p1b p0a
        let zIv  := B.hull zPt zHiB
        let fHi := B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dhB zHiB)))
          (GArb (B.sub p1b (B.mul dhB zHiB)))) (GArb p0a)) (GArb p1b)) (B.mul B.two dhB)
        let fIv := B.hull dOverD fHi.upperBall
        let g0Iv := GValEncl p0a p0b
        let g1Iv := GValEncl p1a p1b
        let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
        let shIv := shEnclNonneg p0a p0b p1a p1b
        let pdLo  := (B.add (B.mul (B.sub B.one dhB) p0a) (B.mul dhB p1a)).lowerBall
        let pdHi  := (B.add (B.mul (B.sub B.one dhB) p0b) (B.mul dhB p1b)).upperBall
        let p1dLo := (B.add (B.mul dhB p0a) (B.mul (B.sub B.one dhB) p1a)).lowerBall
        let p1dHi := (B.add (B.mul dhB p0b) (B.mul (B.sub B.one dhB) p1b)).upperBall
        let gpPd  := GDerivSafe pdLo pdHi
        let gpP1d := GDerivSafe p1dLo p1dHi
        let gp0   := GDerivSafe p0a p0b
        let gp1   := GDerivSafe p1a p1b
        let dF0Direct := B.div (B.sub (B.add (B.mul (B.sub B.one dhB) gpPd) (B.mul dhB gpP1d)) gp0)
          (B.mul B.two dhB)
        let dF1Direct := B.div (B.sub (B.add (B.mul dhB gpPd) (B.mul (B.sub B.one dhB) gpP1d)) gp1)
          (B.mul B.two dhB)
        let gpp0 := (GJet (B.hull p0a pdHi)).2.2
        let gpp1 := (GJet (B.hull p1dLo p1b)).2.2
        let dF0Mvt := B.div (B.sub (B.add (B.mul zIv gpp0) gpP1d) gpPd) B.two
        let dF1Mvt := B.div (B.sub (B.add (B.mul (B.neg zIv) gpp1) gpPd) gpP1d) B.two
        let dF0 := bsel (band dF0Mvt.ok (B.lt dF0Mvt.absMax dF0Direct.absMax)) dF0Mvt dF0Direct
        let dF1 := bsel (band dF1Mvt.ok (B.lt dF1Mvt.absMax dF1Direct.absMax)) dF1Mvt dF1Direct
        let ftFac := B.add spIv (B.mul (B.mul B.two cLam) fIv)
        let dP0 := B.add (B.mul ds2LoB (B.add (B.mul dF0 ftFac) (B.mul fIv (B.mul (B.sub B.one al) gp0))))
          (B.mul (B.mul B.two mu) (B.mul shIv (B.sub B.one (B.div gp0 fourL))))
        let dP1 := B.sub (B.mul ds2LoB (B.add (B.mul dF1 ftFac) (B.mul fIv (B.mul al gp1))))
          (B.mul (B.mul B.two mu) (B.mul shIv (B.sub B.one (B.div gp1 fourL))))
        let rad := B.add (B.mul dP0.absMax h0) (B.mul dP1.absMax h1)
        band (B.pos dOverD) (B.pos (B.sub pm.lowerBall rad))
      else
        false
    else
      false
  else
    false

/-! ## Master Band Witness Proposition (`C2BandHolds`) -/

/-- Complete compositional Check 2 certificate (`Prop`) across ALL `(p₀, p₁) ∈ [0, 1]²` (`p₀ < p₁`)
and `d ∈ [d_lo, d_hi]` for band `b`. -/
structure C2BandHolds (b : BandSpec) : Prop where
  ok1    : checkReg1 b.al.toB b.mu.toB = true
  reg2   : C2Cover
    (checkReg2Leaf b.al.toB b.mu.toB b.lam.toB
      (B.add B.one (B.mul B.two (B.sqrt (B.mul b.al.toB (B.sub B.one b.al.toB))))))
    B.zero B.one B.zero tQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg3ab :
    if decide (b.dLo.num * 1000 ≥ 5 * Int.ofNat b.dLo.den) then
      C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
        B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall
    else
      C2Cover (checkReg3aQuadLeaf b.al.toB b.mu.toB b.lam.toB)
        B.zero pMid B.zero (B.ofInt 1024) b.dLo.toB.lowerBall b.dHi.toB.upperBall ∧
      C2Cover (fun p0a p0b va vb _ _ tag =>
          checkReg3bQuadLeaf b.al.toB b.mu.toB p0a p0b va vb b.dLo.toB.lowerBall b.dHi.toB.upperBall tag)
        B.zero pMid B.zero delta1 b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg3c  : C2Cover (checkReg3cLeaf b.al.toB b.mu.toB b.lam.toB)
    pMid pQuad (B.sub B.one delta1) B.one b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a0 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 3 1024) (B.ofRat 1 32) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a1 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 1 32) (B.ofRat 1 8) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a2 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 1 8) (B.ofRat 7 8) B.zero (B.ofRat 1 16) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a3 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 7 8) (B.ofRat 31 32) B.zero (B.ofRat 1 128) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4a4 : C2Cover (checkReg4aLeaf b.al.toB b.mu.toB)
    (B.ofRat 31 32) (B.ofRat 1009 1024) B.zero (B.ofRat 1 512) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b0 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    B.zero delta0 delta0 (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b1 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    delta0 pQuad pQuad (B.sub B.one delta1) b.dLo.toB.lowerBall b.dHi.toB.upperBall
  reg4b2 : C2Cover (checkReg4bLeaf b.al.toB b.mu.toB b.lam.toB)
    delta0 pQuad delta0 pQuad b.dLo.toB.lowerBall b.dHi.toB.upperBall

end YuHalf.Cert.Check2Eval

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

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Kernel.Defs`: Real Asymmetric Kernel `G`, Corner Functions, and Evaluator Soundness

Defines the mathematical real functions from Section 3 of Adel's `[0.90, 1]` proof:
* Exact rational parameters `cL_real = 672/1000`, `cU_real = -174/1000`, `cV_real = 197/1000`.
* Symmetric excess kernel `b_kern p = 2 (√p + √(1 - p) - 1)` (`D(2p - 1) = 1 + b_kern p / 2`).
* Asymmetric kernel `G_kern p = b_kern p · (1 + (2p - 1) / (1 + b_kern p · λ(b_kern p)))`.
* Dictator normalization `s_real d = b_kern d`, `KOde_real d`, `dOverS2_real d`.
* Cancellation-free corner functions `psi_kern`, `phi1_kern`, `w0_kern`, `gtilde_kern`, `cg_kern`, `cq_kern`.
* Second-difference kernel `Kd_real`, shift `fSh_real`, and two-point functionals `D_twoPt`, `Spair_twoPt`, `sh_twoPt`.
* Soundness contracts connecting `YuHalf.Cert.KernelEval` to these real functions.
-/

namespace YuHalf.Kernel

open Classical
open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-! ## Real Rational Parameters & Band Semantics -/

noncomputable def cL_real : ℝ := 672 / 1000
noncomputable def cU_real : ℝ := -174 / 1000
noncomputable def cV_real : ℝ := 197 / 1000

noncomputable def _root_.YuHalf.Cert.KernelEval.RatPair.toR (p : RatPair) : ℝ :=
  (p.num : ℝ) / (p.den : ℝ)

theorem Bmem_RatPair_toB (p : RatPair) : Bmem p.toB p.toR :=
  Bmem_ofRat p.num p.den

noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.dLoR (b : BandSpec) : ℝ := b.dLo.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.dHiR (b : BandSpec) : ℝ := b.dHi.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.alR  (b : BandSpec) : ℝ := b.al.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.muR  (b : BandSpec) : ℝ := b.mu.toR
noncomputable def _root_.YuHalf.Cert.KernelEval.BandSpec.lamR (b : BandSpec) : ℝ := b.lam.toR

/-- Well-formedness of a band specification on `ℝ`. -/
structure _root_.YuHalf.Cert.KernelEval.BandSpec.Valid (b : BandSpec) : Prop where
  dLo_nonneg : 0 ≤ b.dLoR
  dLo_lt_dHi : b.dLoR < b.dHiR
  dHi_le_max : b.dHiR ≤ 1 / 20
  al_gt_half : 1 / 2 < b.alR
  al_lt_one  : b.alR < 1
  mu_pos     : 0 < b.muR
  mu_lt_lam  : b.muR < b.lamR

/-! ## Real Kernel & Auxiliary Functions -/

/-- `b(p) = 2 (√p + √(1 - p) - 1)` on `[0, 1]`. -/
noncomputable def b_kern (p : ℝ) : ℝ :=
  2 * (Real.sqrt p + Real.sqrt (1 - p) - 1)

/-- `λ(h) = L + U h + V h²`. -/
noncomputable def lam_poly (h : ℝ) : ℝ :=
  cL_real + cU_real * h + cV_real * h ^ 2

/-- Asymmetric rational-algebraic kernel `G(p) = h (1 + (2p - 1) / (1 + h λ(h)))` where `h = b(p)`. -/
noncomputable def G_kern (p : ℝ) : ℝ :=
  let h := b_kern p
  h * (1 + (2 * p - 1) / (1 + h * lam_poly h))

/-- Dictator normalization `s(d) = b(d) = 2 (√d + √(1 - d) - 1)` on `d ∈ [0, 1/2]`. -/
noncomputable def s_real (d : ℝ) : ℝ := b_kern d

/-- Scale-free ODE normalization `K_ode(d) = 4 d (1 - d) / s(d)²` for `d > 0`, extended by `1` at `d = 0`. -/
noncomputable def KOde_real (d : ℝ) : ℝ :=
  if d = 0 then 1
  else (1 - d) / (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2

/-- Ratio `d / s(d)²` extended continuously by `1/4` at `d = 0`. -/
noncomputable def dOverS2_real (d : ℝ) : ℝ :=
  1 / (4 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2)

/-- Cancellation-free corner function `ψ(t) = (4 L t² - G(t²)) / t³` on `t ∈ [0, 3/4]`. -/
noncomputable def psi_kern (t : ℝ) : ℝ :=
  let sq := Real.sqrt (1 - t ^ 2)
  let beta := 2 - 2 * t / (1 + sq)
  let h := t * beta
  let lam := cL_real + h * (cU_real + cV_real * h)
  (2 * cL_real * (2 + beta) / (1 + sq) - beta ^ 3 * (cU_real + cV_real * h)
    + 2 * beta * (2 * cL_real * lam - 1)) / (1 + h * lam)

noncomputable def phi1_kern (t : ℝ) : ℝ :=
  (3 * psi_kern t + t * deriv psi_kern t) / 2

noncomputable def w0_kern (t : ℝ) : ℝ :=
  (3 * psi_kern t + 5 * t * deriv psi_kern t + t ^ 2 * deriv (deriv psi_kern) t) / 4

/-- Cancellation-free `G̃(t) = G(1 - t²) / t` on `t ∈ [0, 3/4]`. -/
noncomputable def gtilde_kern (t : ℝ) : ℝ :=
  4 - 4 * t * (cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4)

noncomputable def cg_kern (t : ℝ) : ℝ :=
  cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4

noncomputable def cq_kern (t : ℝ) : ℝ :=
  1 / Real.sqrt (1 - t ^ 2) - t * phi1_kern t / 2

/-- Exact square-root second-difference kernel `K_d(a, b)`. -/
noncomputable def Kd_real (d a b : ℝ) : ℝ :=
  let m := a * b + d * (1 - d) * (b - a) ^ 2
  1 / ((Real.sqrt m + Real.sqrt (a * b)) *
       (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b))

/-- Strictly increasing shift `f_sh(p) = p - G(p) / (4 L)`. -/
noncomputable def fSh_real (p : ℝ) : ℝ :=
  p - G_kern p / (4 * cL_real)

/-- First-order kernel derivative extended to `[0, 1)` with `G'_+(0) = 4 L`. -/
noncomputable def G_deriv1 (p : ℝ) : ℝ :=
  if p = 0 then 4 * cL_real else deriv G_kern p

/-! ## Two-Point Functionals (Theorem 5.1) -/

noncomputable def D_twoPt (p0 p1 d : ℝ) : ℝ :=
  (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0)) - G_kern p0 - G_kern p1) / 2

noncomputable def Spair_twoPt (al p0 p1 : ℝ) : ℝ :=
  al * G_kern p1 + (1 - al) * G_kern p0

noncomputable def sh_twoPt (p0 p1 : ℝ) : ℝ :=
  fSh_real p1 - fSh_real p0

/-! ## Fundamental Algebraic & Analytic Identities (Lemma 3.1 & Corner Identities) -/

theorem b_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ b_kern p := by
  unfold b_kern
  have h1mp : 0 ≤ 1 - p := by linarith
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hsq : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg (1 - p)
  have hmul : 0 ≤ Real.sqrt p * Real.sqrt (1 - p) := mul_nonneg hsp hsq
  have hsq1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hsq2 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt h1mp
  nlinarith [sq_nonneg (Real.sqrt p + Real.sqrt (1 - p) - 1)]

theorem b_kern_symm (p : ℝ) : b_kern (1 - p) = b_kern p := by
  unfold b_kern
  rw [sub_sub_cancel]
  ring

/-- Bridge to `YuHalf.Spec.D`: `D (2p - 1) = 1 + b(p) / 2` for all `p ∈ [0, 1]`. -/
theorem D_spec_eq_b_kern {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    YuHalf.Spec.D (2 * p - 1) = 1 + b_kern p / 2 := by
  unfold YuHalf.Spec.D b_kern
  have h1mp : 0 ≤ 1 - p := by linarith
  have hprod : 1 - (2 * p - 1) ^ 2 = (2 * Real.sqrt p * Real.sqrt (1 - p)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt h1mp]; ring
  have hnn1 : 0 ≤ 2 * Real.sqrt p * Real.sqrt (1 - p) := by positivity
  rw [hprod, Real.sqrt_sq hnn1]
  have hsum : 1 + 2 * Real.sqrt p * Real.sqrt (1 - p) = (Real.sqrt p + Real.sqrt (1 - p)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hp0, Real.sq_sqrt h1mp]; ring
  have hnn2 : 0 ≤ Real.sqrt p + Real.sqrt (1 - p) := by positivity
  rw [hsum, Real.sqrt_sq hnn2]; ring

/-- Pole-freedom: `λ(h) > 633 / 1000 > 0` for all `h ∈ ℝ`, so `1 + b(p) λ(b(p)) ≥ 1` on `[0, 1]`. -/
theorem lam_poly_pos (h : ℝ) : (633 : ℝ) / 1000 < lam_poly h := by
  unfold lam_poly cL_real cU_real cV_real
  have hsq : 0 ≤ (h - 174 / 394) ^ 2 := sq_nonneg _
  nlinarith

theorem den_G_ge_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + b_kern p * lam_poly (b_kern p) := by
  have hb := b_kern_nonneg hp0 hp1
  have hl := lam_poly_pos (b_kern p)
  nlinarith

/-- Dual kernel sum identity (Lemma 3.1(2)): `G(p) + G(1 - p) = 2 b(p)`. -/
theorem G_kern_add_symm (p : ℝ) : G_kern p + G_kern (1 - p) = 2 * b_kern p := by
  unfold G_kern
  simp only [b_kern_symm]
  set d := 1 + b_kern p * lam_poly (b_kern p)
  by_cases hd : d = 0
  · simp [hd]; ring
  · field_simp [hd]; ring

theorem G_kern_zero : G_kern 0 = 0 := by
  unfold G_kern b_kern; simp

theorem G_kern_one : G_kern 1 = 0 := by
  unfold G_kern b_kern; simp

theorem s_real_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) : 0 < s_real d := by
  unfold s_real b_kern
  have h1md : 0 < 1 - d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : 0 < Real.sqrt (1 - d) := Real.sqrt_pos.mpr h1md
  have hmul : 0 < Real.sqrt d * Real.sqrt (1 - d) := mul_pos hsd hsq
  have hsq1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hsq2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md.le
  nlinarith

theorem s_real_strictMonoOn : StrictMonoOn s_real (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  unfold s_real b_kern
  have h1mx : 0 ≤ 1 - x := by linarith
  have h1my : 0 ≤ 1 - y := by linarith
  have hprod_lt : x * (1 - x) < y * (1 - y) := by
    have : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
    have hpos : 0 < (y - x) * (1 - x - y) := mul_pos (by linarith) (by linarith)
    linarith
  have hsqrt_lt : Real.sqrt (x * (1 - x)) < Real.sqrt (y * (1 - y)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hx0 h1mx) hprod_lt
  rw [Real.sqrt_mul hx0, Real.sqrt_mul hy0] at hsqrt_lt
  set A := Real.sqrt x + Real.sqrt (1 - x)
  set Bv := Real.sqrt y + Real.sqrt (1 - y)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bv := by positivity
  have hA2 : A ^ 2 = 1 + 2 * (Real.sqrt x * Real.sqrt (1 - x)) := by
    dsimp [A]; rw [add_sq, Real.sq_sqrt hx0, Real.sq_sqrt h1mx]; ring
  have hB2 : Bv ^ 2 = 1 + 2 * (Real.sqrt y * Real.sqrt (1 - y)) := by
    dsimp [Bv]; rw [add_sq, Real.sq_sqrt hy0, Real.sq_sqrt h1my]; ring
  have hAB2 : A ^ 2 < Bv ^ 2 := by linarith
  have hAB : A < Bv := by nlinarith
  linarith

private theorem s_real_eq_sqrt_mul_den {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    s_real d = 2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) := by
  unfold s_real b_kern
  have h1md : 0 ≤ 1 - d := by linarith
  have hden : 1 + Real.sqrt (1 - d) ≠ 0 := by positivity
  have hsq1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have hsq2 : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
  field_simp [hden]
  linear_combination hsq1 + hsq2

theorem KOde_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    KOde_real d = 4 * d * (1 - d) / (s_real d) ^ 2 := by
  unfold KOde_real
  rw [if_neg hd0.ne']
  have hs := s_real_eq_sqrt_mul_den hd0.le (by linarith)
  have hsq : (s_real d) ^ 2 = 4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    rw [hs]
    have : (2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) ^ 2 =
        4 * Real.sqrt d ^ 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by ring
    rw [this, Real.sq_sqrt hd0.le]
  rw [hsq]
  have hd_ne : (4 : ℝ) * d ≠ 0 := by positivity
  have : 4 * d * (1 - d) / (4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) =
      ((4 * d) * (1 - d)) / ((4 * d) * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) := by ring
  rw [this, mul_div_mul_left _ _ hd_ne]

theorem dOverS2_real_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    dOverS2_real d = d / (s_real d) ^ 2 := by
  unfold dOverS2_real
  have hs := s_real_eq_sqrt_mul_den hd0.le (by linarith)
  have hsq : (s_real d) ^ 2 = 4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    rw [hs]
    have : (2 * Real.sqrt d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d)))) ^ 2 =
        4 * Real.sqrt d ^ 2 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by ring
    rw [this, Real.sq_sqrt hd0.le]
  rw [hsq]
  have hd_ne : d ≠ 0 := hd0.ne'
  have : d / (4 * d * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2) =
      (d * 1) / (d * (4 * (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2)) := by ring
  rw [this, mul_div_mul_left _ _ hd_ne]

private theorem b_kern_sq_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    b_kern (t ^ 2) = t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2))) := by
  unfold b_kern
  rw [Real.sqrt_sq ht0]
  have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  set sq := Real.sqrt (1 - t ^ 2)
  have hden : 1 + sq ≠ 0 := by positivity
  have hsq2 : sq ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2
  field_simp [hden]
  linear_combination hsq2

private theorem G_kern_corner_zero_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G_kern (t ^ 2) = 4 * cL_real * t ^ 2 - t ^ 3 * psi_kern t := by
  have hb := b_kern_sq_eq ht0 ht1
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 ≤ 1 := by nlinarith
  have hdenG : 1 + b_kern (t ^ 2) * lam_poly (b_kern (t ^ 2)) ≠ 0 := by
    linarith [den_G_ge_one ht2_0 ht2_1]
  unfold G_kern psi_kern
  dsimp only
  set sq := Real.sqrt (1 - t ^ 2)
  generalize hbeta_def : 2 - 2 * t / (1 + sq) = beta
  have hb' : b_kern (t ^ 2) = t * beta := by rw [← hbeta_def]; exact hb
  have hlam : lam_poly (t * beta) = cL_real + t * beta * (cU_real + cV_real * (t * beta)) := by
    unfold lam_poly; ring
  rw [hb'] at hdenG ⊢
  rw [hlam] at hdenG ⊢
  set d := 1 + t * beta * (cL_real + t * beta * (cU_real + cV_real * (t * beta)))
  have hd_ne : d ≠ 0 := hdenG
  have hbeta_eq : 2 * t / (1 + sq) = 2 - beta := by rw [← hbeta_def]; ring
  have ht1_eq : t * (2 * cL_real * (2 + beta) / (1 + sq)) =
      cL_real * (2 + beta) * (2 - beta) := by
    calc t * (2 * cL_real * (2 + beta) / (1 + sq))
        = cL_real * (2 + beta) * (2 * t / (1 + sq)) := by ring
      _ = cL_real * (2 + beta) * (2 - beta) := by rw [hbeta_eq]
  apply mul_right_cancel₀ hd_ne
  have hlhs : t * beta * (1 + (2 * t ^ 2 - 1) / d) * d =
      t * beta * (d + (2 * t ^ 2 - 1)) := by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ hd_ne]
  set num := 2 * cL_real * (2 + beta) / (1 + sq) -
      beta ^ 3 * (cU_real + cV_real * (t * beta)) +
      2 * beta * (2 * cL_real * (cL_real + t * beta * (cU_real + cV_real * (t * beta))) - 1)
  have hrhs : (4 * cL_real * t ^ 2 - t ^ 3 * (num / d)) * d =
      4 * cL_real * t ^ 2 * d - t ^ 3 * num := by
    rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hd_ne]
  rw [hlhs, hrhs]
  dsimp [d, num]
  linear_combination t ^ 2 * ht1_eq

/-- Corner expansion `4 L t² - G(t²) = t³ ψ(t)` for `t ∈ [0, 3/4]`. -/
theorem G_kern_corner_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    G_kern (t ^ 2) = 4 * cL_real * t ^ 2 - t ^ 3 * psi_kern t :=
  G_kern_corner_zero_lt_one ht0 (by linarith)

/-- Corner expansion `G(1 - t²) = t G̃(t)` for `t ∈ [0, 3/4]`. -/
theorem G_kern_corner_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    G_kern (1 - t ^ 2) = t * gtilde_kern t := by
  have hsym := G_kern_add_symm (t ^ 2)
  have hcz := G_kern_corner_zero ht0 ht1
  have hb := b_kern_sq_eq ht0 (by linarith)
  have h1 : G_kern (1 - t ^ 2) = 2 * b_kern (t ^ 2) - G_kern (t ^ 2) := by linarith
  rw [h1, hb, hcz]
  unfold gtilde_kern
  set sq := Real.sqrt (1 - t ^ 2)
  have hden : 1 + sq ≠ 0 := by positivity
  field_simp [hden]
  ring

/-! ### Private Jet Composition Helpers for `G_kern` and `psi_kern` -/

private theorem ej2_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet2At (fun y => y) x (Jet2.var p) :=
  ⟨_, _, HasJet2At.var hx⟩

private theorem ej2_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y + g y) x (Jet2.add ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.add hb⟩

private theorem ej2_neg {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => -f y) x (Jet2.neg ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.neg⟩

private theorem ej2_sub {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y - g y) x (Jet2.sub ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.sub hb⟩

private theorem ej2_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv * f y) x (Jet2.scale s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.scale hs⟩

private theorem ej2_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv + f y) x (Jet2.addConst s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.addConst hs⟩

private theorem ej2_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y * g y) x (Jet2.mul ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.mul hb⟩

private theorem ej2_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) (hg : g x ≠ 0) :
    ExistsJet2At (fun y => f y / g y) x (Jet2.div ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩
  exact ⟨_, _, ha.div hb hg⟩

private theorem ej2_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hf : 0 < f x) :
    ExistsJet2At (fun y => Real.sqrt (f y)) x (Jet2.sqrt ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.sqrt hf⟩

private theorem ej2_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet2At g x ja := by
  rwa [← funext hfg]

private theorem G_kern_existsJet2At {pB : B} {p : ℝ}
    (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    ExistsJet2At G_kern p (GTaylor2 pB) := by
  unfold GTaylor2
  have hcL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
  have hcU : Bmem cU cU_real := by simpa [cU_real, cU, neg_div] using Bmem_ofRat (-174) 1000
  have hcV : Bmem cV cV_real := by simpa [cV_real, cV] using Bmem_ofRat 197 1000
  have hpj : ExistsJet2At (fun y => y) p (Jet2.var pB) := ej2_var hp
  have hom : ExistsJet2At (fun y => 1 - y) p ⟨B.sub B.one pB, B.neg B.one, B.zero⟩ :=
    ⟨fun _ => -1, fun _ => 0,
      Filter.Eventually.of_forall fun y => (hasDerivAt_id y).const_sub (1 : ℝ),
      hasDerivAt_const p (-1 : ℝ),
      Bmem_sub Bmem_one hp, Bmem_neg Bmem_one, by rw [zero_div]; exact Bmem_zero⟩
  have hsp := ej2_sqrt hpj hp0
  have hsom := ej2_sqrt hom (by linarith)
  have hh0 := ej2_scale Bmem_two (ej2_addConst (Bmem_neg Bmem_one) (ej2_add hsp hsom))
  have hh : ExistsJet2At b_kern p
      (Jet2.scale B.two (Jet2.addConst (B.neg B.one)
        (Jet2.add (Jet2.sqrt (Jet2.var pB))
          (Jet2.sqrt ⟨B.sub B.one pB, B.neg B.one, B.zero⟩)))) :=
    ej2_congr hh0 fun y => by unfold b_kern; ring
  have hh2 := ej2_mul hh hh
  have hlam0 := ej2_addConst hcL (ej2_add (ej2_scale hcU hh) (ej2_scale hcV hh2))
  have hlam : ExistsJet2At (fun y => lam_poly (b_kern y)) p _ :=
    ej2_congr hlam0 fun y => by unfold lam_poly; ring
  have hhlam := ej2_mul hh hlam
  have hden := ej2_addConst Bmem_one hhlam
  have hden_ne : 1 + b_kern p * lam_poly (b_kern p) ≠ 0 := by
    linarith [den_G_ge_one hp0.le hp1.le]
  have hnum : ExistsJet2At (fun y => 2 * y - 1) p
      ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring),
      hasDerivAt_const p (2 : ℝ),
      Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one, Bmem_two,
      by rw [zero_div]; exact Bmem_zero⟩
  have hfrac := ej2_div hnum hden hden_ne
  have hfac := ej2_addConst Bmem_one hfrac
  exact ej2_congr (ej2_mul hh hfac) fun y => by unfold G_kern; rfl

private def psiJetRaw (t : B) : Jet2 :=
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
  Jet2.div num (Jet2.addConst B.one hl)

private theorem psi_kern_existsJet2At {tB : B} {t : ℝ}
    (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ExistsJet2At psi_kern t (psiJetRaw tB) := by
  unfold psiJetRaw
  have hcL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
  have hcU : Bmem cU cU_real := by simpa [cU_real, cU, neg_div] using Bmem_ofRat (-174) 1000
  have hcV : Bmem cV cV_real := by simpa [cV_real, cV] using Bmem_ofRat 197 1000
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two hcL
  have htj := ej2_var ht
  have hom : ExistsJet2At (fun y => 1 - y ^ 2) t
      ⟨B.sub B.one (B.sq tB), B.neg (B.mul B.two tB), B.neg B.one⟩ :=
    ⟨fun y => -(2 * y), fun _ => -2,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring),
      (((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg).congr_deriv (by ring),
      Bmem_sub Bmem_one (Bmem_sq ht),
      Bmem_neg (Bmem_mul Bmem_two ht),
      by norm_num; exact Bmem_neg Bmem_one⟩
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq := ej2_sqrt hom h1mt2_pos
  have hden1 := ej2_addConst Bmem_one hsq
  have hden1_ne : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
  have h2t : ExistsJet2At (fun y => 2 * y) t ⟨B.mul B.two tB, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring),
      hasDerivAt_const t (2 : ℝ),
      Bmem_mul Bmem_two ht, Bmem_two, by rw [zero_div]; exact Bmem_zero⟩
  have hfrac1 := ej2_div h2t hden1 hden1_ne
  have hbeta := ej2_addConst Bmem_two (ej2_neg hfrac1)
  have hh := ej2_mul htj hbeta
  have hh2 := ej2_mul hh hh
  have hlam := ej2_addConst hcL (ej2_add (ej2_scale hcU hh) (ej2_scale hcV hh2))
  have ht1 := ej2_div (ej2_scale htwoL (ej2_addConst Bmem_two hbeta)) hden1 hden1_ne
  have hb3 := ej2_mul (ej2_mul hbeta hbeta) hbeta
  have ht2 := ej2_mul hb3 (ej2_addConst hcU (ej2_scale hcV hh))
  have ht3 := ej2_mul (ej2_scale Bmem_two hbeta)
    (ej2_addConst (Bmem_neg Bmem_one) (ej2_scale htwoL hlam))
  have hnum := ej2_add (ej2_sub ht1 ht2) ht3
  have hhl := ej2_mul hh hlam
  have hden2_ne :
      1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
        (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
          cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
            (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) ≠ 0 := by
    set hval := t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)))
    have hbeta_nonneg : 0 ≤ 2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hden_gt : 1 < 1 + Real.sqrt (1 - t ^ 2) := by
        linarith [Real.sqrt_pos.mpr h1mt2_pos]
      have hle : 2 * t ≤ 2 * (1 + Real.sqrt (1 - t ^ 2)) := by linarith
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      exact hle
    have hh_nonneg : 0 ≤ hval := mul_nonneg ht0 hbeta_nonneg
    have hrewrite :
        1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
          (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
            cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
              (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) =
        1 + hval * lam_poly hval := by
      unfold lam_poly; dsimp [hval]; ring
    rw [hrewrite]
    have hl := lam_poly_pos hval
    nlinarith
  exact ej2_congr (ej2_div hnum (ej2_addConst Bmem_one hhl) hden2_ne) fun y => by
    unfold psi_kern
    dsimp only
    congr 1 <;> ring

/-- Exact corner derivative identities on `t ∈ (0, 3/4]`. -/
theorem G_deriv_corner_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 3 / 4) :
    deriv G_kern (t ^ 2) = 4 * cL_real - t * phi1_kern t ∧
    -deriv (deriv G_kern) (t ^ 2) = w0_kern t / t ∧
    -deriv (deriv G_kern) (1 - t ^ 2) =
      (1 - t ^ 2 * w0_kern t) / t ^ 3 + (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
  have hdum : ∀ x : ℝ, Bmem ⟨0, 0, false⟩ x := fun _ h => Bool.noConfusion h
  have hG_jet : ∀ {p : ℝ}, 0 < p → p < 1 →
      HasJet2At G_kern (deriv G_kern) (deriv (deriv G_kern)) p (GTaylor2 ⟨0, 0, false⟩) :=
    fun hp0 hp1 => (G_kern_existsJet2At (hdum _) hp0 hp1).to_deriv
  have hPsi_jet : ∀ {y : ℝ}, 0 ≤ y → y < 1 →
      HasJet2At psi_kern (deriv psi_kern) (deriv (deriv psi_kern)) y (psiJetRaw ⟨0, 0, false⟩) :=
    fun hy0 hy1 => (psi_kern_existsJet2At (hdum _) hy0 hy1).to_deriv
  have hd1_all : ∀ y : ℝ, 0 < y → y < 1 →
      deriv G_kern (y ^ 2) = 4 * cL_real - y * phi1_kern y := by
    intro y hy0 hy1
    have hy2_0 : 0 < y ^ 2 := sq_pos_of_pos hy0
    have hy2_1 : y ^ 2 < 1 := by nlinarith
    have hg := (hG_jet hy2_0 hy2_1).deriv1.self_of_nhds
    have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y :=
      (hasDerivAt_pow 2 y).congr_deriv (by ring)
    have hcomp1 := hg.comp_of_eq y hp2 rfl
    have heq : (G_kern ∘ fun z : ℝ => z ^ 2) =ᶠ[nhds y]
        (fun z : ℝ => 4 * cL_real * z ^ 2 - z ^ 3 * psi_kern z) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hy0, hy1⟩] with z hz
      exact G_kern_corner_zero_lt_one hz.1.le hz.2.le
    have hpPsi := (hPsi_jet hy0.le hy1).deriv1.self_of_nhds
    have hp3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * y ^ 2) y :=
      (hasDerivAt_pow 3 y).congr_deriv (by ring)
    have hrhs := (hp2.const_mul (4 * cL_real)).fun_sub (hp3.fun_mul hpPsi)
    have huniq := hcomp1.unique (hrhs.congr_of_eventuallyEq heq)
    have hy_ne : y ≠ 0 := hy0.ne'
    unfold phi1_kern
    apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hy_ne)
    calc deriv G_kern (y ^ 2) * (2 * y)
        = 4 * cL_real * (2 * y) - (3 * y ^ 2 * psi_kern y + y ^ 3 * deriv psi_kern y) := by
          linarith [huniq]
      _ = (4 * cL_real - y * ((3 * psi_kern y + y * deriv psi_kern y) / 2)) * (2 * y) := by ring
  have ht_lt1 : t < 1 := by linarith
  have hpart1 : deriv G_kern (t ^ 2) = 4 * cL_real - t * phi1_kern t :=
    hd1_all t ht0 ht_lt1
  have hpart2 : -deriv (deriv G_kern) (t ^ 2) = w0_kern t / t := by
    have ht2_0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hg2 := (hG_jet ht2_0 ht2_1).deriv2
    have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    have hcomp2 := hg2.comp_of_eq t hp2 rfl
    have heq2 : (deriv G_kern ∘ fun z : ℝ => z ^ 2) =ᶠ[nhds t]
        (fun z : ℝ => 4 * cL_real - (3 * z * psi_kern z + z ^ 2 * deriv psi_kern z) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht_lt1⟩] with z hz
      dsimp only [Function.comp_apply]
      rw [hd1_all z hz.1 hz.2]
      unfold phi1_kern; ring
    have hpPsi1 := (hPsi_jet ht0.le ht_lt1).deriv1.self_of_nhds
    have hpPsi2 := (hPsi_jet ht0.le ht_lt1).deriv2
    have hlin : HasDerivAt (fun z : ℝ => 3 * z) 3 t :=
      ((hasDerivAt_id t).const_mul (3 : ℝ)).congr_deriv (by ring)
    have htermA := hlin.fun_mul hpPsi1
    have htermB := hp2.fun_mul hpPsi2
    have hrhs2 := (hasDerivAt_const t (4 * cL_real)).fun_sub ((htermA.fun_add htermB).div_const 2)
    have huniq2 := hcomp2.unique (hrhs2.congr_of_eventuallyEq heq2)
    have ht_ne : t ≠ 0 := ht0.ne'
    rw [eq_div_iff ht_ne]
    unfold w0_kern
    linarith
  have hpart3 : -deriv (deriv G_kern) (1 - t ^ 2) =
      (1 - t ^ 2 * w0_kern t) / t ^ 3 + (1 - t ^ 2) ^ (-(3 : ℝ) / 2) := by
    have ht2_0 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hd_symm1 : ∀ p : ℝ, 0 < p → p < 1 →
        -deriv G_kern (1 - p) =
          2 * p ^ (-(1 : ℝ) / 2) - 2 * (1 - p) ^ (-(1 : ℝ) / 2) - deriv G_kern p := by
      intro p hp0 hp1
      have h1mp0 : 0 < 1 - p := by linarith
      have h1mp1 : 1 - p < 1 := by linarith
      have hg := (hG_jet h1mp0 h1mp1).deriv1.self_of_nhds
      have hm : HasDerivAt (fun q : ℝ => 1 - q) (-1) p :=
        (hasDerivAt_id p).const_sub (1 : ℝ)
      have hlhs1 := hg.comp_of_eq p hm rfl
      have heq_b : (G_kern ∘ fun q : ℝ => 1 - q) =ᶠ[nhds p]
          (fun q : ℝ => 4 * q ^ ((1 : ℝ) / 2) + 4 * ((fun x : ℝ => x ^ ((1 : ℝ) / 2)) ∘ fun r => 1 - r) q - 4 - G_kern q) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with q hq
        dsimp only [Function.comp_apply]
        have hsym := G_kern_add_symm q
        have h1 : G_kern (1 - q) = 2 * b_kern q - G_kern q := by linarith
        rw [h1]
        unfold b_kern
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        ring
      have hr1 : HasDerivAt (fun q : ℝ => q ^ ((1 : ℝ) / 2))
          (((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 2 - 1)) p :=
        Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
      have hr2 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl h1mp0.ne')).comp_of_eq p hm rfl
      have hg_p := (hG_jet hp0 hp1).deriv1.self_of_nhds
      have hrhs1 := (((hr1.const_mul 4).fun_add (hr2.const_mul 4)).sub_const 4).fun_sub hg_p
      have huniq1 := hlhs1.unique (hrhs1.congr_of_eventuallyEq heq_b)
      have hexp : ((1 : ℝ) / 2 - 1) = -(1 : ℝ) / 2 := by norm_num
      rw [hexp] at huniq1
      linarith
    have p0 := ht2_0
    have p1 := ht2_1
    have h1mp0 : 0 < 1 - t ^ 2 := by linarith
    have h1mp1 : 1 - t ^ 2 < 1 := by linarith
    have hg2 := (hG_jet h1mp0 h1mp1).deriv2
    have hm : HasDerivAt (fun q : ℝ => 1 - q) (-1) (t ^ 2) :=
      (hasDerivAt_id (t ^ 2)).const_sub (1 : ℝ)
    have hlhs2 := (hg2.comp_of_eq (t ^ 2) hm rfl).fun_neg
    have heq_d1 : (fun q : ℝ => -(deriv G_kern ∘ fun r => 1 - r) q) =ᶠ[nhds (t ^ 2)]
        (fun q : ℝ => 2 * q ^ (-(1 : ℝ) / 2) - 2 * ((fun x : ℝ => x ^ (-(1 : ℝ) / 2)) ∘ fun r => 1 - r) q - deriv G_kern q) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨p0, p1⟩] with q hq
      dsimp only [Function.comp_apply]
      exact hd_symm1 q hq.1 hq.2
    have hr1' : HasDerivAt (fun q : ℝ => q ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * (t ^ 2) ^ (-(1 : ℝ) / 2 - 1)) (t ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl p0.ne')
    have hr2' := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl h1mp0.ne')).comp_of_eq (t ^ 2) hm rfl
    have hg2_p := (hG_jet p0 p1).deriv2
    have hrhs2 := ((hr1'.const_mul 2).fun_sub (hr2'.const_mul 2)).fun_sub hg2_p
    have huniq2 := hlhs2.unique (hrhs2.congr_of_eventuallyEq heq_d1)
    have hexp2 : (-(1 : ℝ) / 2 - 1) = -(3 : ℝ) / 2 := by norm_num
    rw [hexp2] at huniq2
    have ht2_rpow : (t ^ 2) ^ (-(3 : ℝ) / 2) = 1 / t ^ 3 := by
      have hsq_eq : (t ^ 2 : ℝ) = t ^ (2 : ℝ) := (Real.rpow_two t).symm
      rw [hsq_eq, ← Real.rpow_mul ht0.le]
      have hm3 : (2 : ℝ) * (-(3 : ℝ) / 2) = -(3 : ℝ) := by norm_num
      rw [hm3, Real.rpow_neg ht0.le]
      have hp3 : t ^ (3 : ℝ) = t ^ (3 : ℕ) := Real.rpow_natCast t 3
      rw [hp3, one_div]
    rw [ht2_rpow] at huniq2
    have hsub : 1 / t ^ 3 - w0_kern t / t = (1 - t ^ 2 * w0_kern t) / t ^ 3 := by
      have ht_ne : t ≠ 0 := ht0.ne'
      field_simp [ht_ne]
    linarith [hpart2, huniq2, hsub]
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Square-root second-difference identity (eq. 11 in paper). -/
theorem sqrt_second_diff_eq {d a b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hb0 : 0 < b) (had : 0 < a + d) :
    Real.sqrt (a + d * (b - a)) + Real.sqrt (b - d * (b - a)) - Real.sqrt a - Real.sqrt b =
      2 * d * (1 - d) * (b - a) ^ 2 * Kd_real d a b := by
  unfold Kd_real
  dsimp only
  set u := a + d * (b - a)
  set v := b - d * (b - a)
  set m := a * b + d * (1 - d) * (b - a) ^ 2
  have h1md : 0 ≤ 1 - d := by linarith
  have hba : 0 ≤ b - a := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; nlinarith
  have hv0 : 0 ≤ v := by dsimp [v]; nlinarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb0.le
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have huv_eq : u * v = m := by dsimp [u, v, m]; ring
  have hsqrt_uv : Real.sqrt u * Real.sqrt v = Real.sqrt m := by
    rw [← Real.sqrt_mul hu0, huv_eq]
  have hsum_sq : (Real.sqrt u + Real.sqrt v) ^ 2 = a + b + 2 * Real.sqrt m := by
    rw [add_sq, Real.sq_sqrt hu0, Real.sq_sqrt hv0, mul_assoc 2, hsqrt_uv]
    dsimp [u, v]; ring
  have hsqrt_sum : Real.sqrt (a + b + 2 * Real.sqrt m) = Real.sqrt u + Real.sqrt v := by
    rw [← hsum_sq, Real.sqrt_sq (by positivity)]
  have hab_sq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt (a * b) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb0.le, mul_assoc 2, ← Real.sqrt_mul ha]
    ring
  have hm_sub : (Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b)) =
      d * (1 - d) * (b - a) ^ 2 := by
    have : (Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b)) =
        Real.sqrt m ^ 2 - Real.sqrt (a * b) ^ 2 := by ring
    rw [this, Real.sq_sqrt hm0, Real.sq_sqrt hab0]
    dsimp [m]; ring
  have hd1_pos : 0 < Real.sqrt m + Real.sqrt (a * b) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hd_pos : 0 < d := by linarith
      have h1md_pos : 0 < 1 - d := by linarith
      have hm_pos : 0 < m := by
        dsimp [m]; rw [sub_zero, zero_mul, zero_add]
        positivity
      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (mul_pos ha_pos hb0))
  have hd2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b := by
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
    positivity
  have hprod_eq :
      (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
        ((Real.sqrt m + Real.sqrt (a * b)) *
          (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b)) =
        2 * d * (1 - d) * (b - a) ^ 2 := by
    rw [hsqrt_sum]
    have hdiff1 : (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
        (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b) =
        (Real.sqrt u + Real.sqrt v) ^ 2 - (Real.sqrt a + Real.sqrt b) ^ 2 := by ring
    have hdiff2 : (Real.sqrt u + Real.sqrt v) ^ 2 - (Real.sqrt a + Real.sqrt b) ^ 2 =
        2 * (Real.sqrt m - Real.sqrt (a * b)) := by
      rw [hsum_sq, hab_sq]; ring
    calc (Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
          ((Real.sqrt m + Real.sqrt (a * b)) *
            (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b))
        = ((Real.sqrt u + Real.sqrt v - Real.sqrt a - Real.sqrt b) *
            (Real.sqrt u + Real.sqrt v + Real.sqrt a + Real.sqrt b)) *
            (Real.sqrt m + Real.sqrt (a * b)) := by ring
      _ = 2 * ((Real.sqrt m - Real.sqrt (a * b)) * (Real.sqrt m + Real.sqrt (a * b))) := by
            rw [hdiff1, hdiff2]; ring
      _ = 2 * d * (1 - d) * (b - a) ^ 2 := by rw [hm_sub]; ring
  have hden_ne : (Real.sqrt m + Real.sqrt (a * b)) *
      (Real.sqrt (a + b + 2 * Real.sqrt m) + Real.sqrt a + Real.sqrt b) ≠ 0 :=
    (mul_pos hd1_pos hd2_pos).ne'
  have _ := hb1
  rw [mul_one_div, eq_div_iff hden_ne]
  exact hprod_eq

/-! ## Soundness of `YuHalf.Cert.KernelEval` Pure-Core Evaluators -/

theorem Bmem_cL : Bmem cL cL_real := by simpa [cL_real, cL] using Bmem_ofRat 672 1000
theorem Bmem_cU : Bmem cU cU_real := by simpa [cU_real, cU, neg_div] using Bmem_ofRat (-174) 1000
theorem Bmem_cV : Bmem cV cV_real := by simpa [cV_real, cV] using Bmem_ofRat 197 1000

theorem Bmem_bArb {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Bmem (bArb pB) (b_kern p) := by
  have _ := hp0; have _ := hp1
  unfold bArb b_kern
  exact Bmem_mul Bmem_two
    (Bmem_sub (Bmem_add (Bmem_sqrtNonneg hp) (Bmem_sqrtNonneg (Bmem_sub Bmem_one hp))) Bmem_one)

theorem Bmem_GArb {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Bmem (GArb pB) (G_kern p) := by
  unfold GArb G_kern
  have hb := Bmem_bArb hp hp0 hp1
  have hpoly : Bmem (B.add cL (B.add (B.mul cU (bArb pB)) (B.mul cV (B.sq (bArb pB)))))
      (lam_poly (b_kern p)) := by
    have h := Bmem_add Bmem_cL
      (Bmem_add (Bmem_mul Bmem_cU hb) (Bmem_mul Bmem_cV (Bmem_sq hb)))
    have heq : cL_real + (cU_real * b_kern p + cV_real * b_kern p ^ 2) =
        lam_poly (b_kern p) := by unfold lam_poly; ring
    rwa [heq] at h
  exact Bmem_mul hb
    (Bmem_add Bmem_one
      (Bmem_div (Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one)
        (Bmem_add Bmem_one (Bmem_mul hb hpoly))))

theorem Bmem_sArb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (sArb dB) (s_real d) := by
  unfold sArb eta0Arb
  by_cases heq : B.exactEq dB B.zero = true
  · rw [if_pos heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    have hs0 : s_real 0 = 2 * 0 := by unfold s_real b_kern; simp
    rw [hs0]
    exact Bmem_mul Bmem_two Bmem_zero
  · rw [if_neg heq]
    have h1md : 0 ≤ 1 - d := by linarith
    have hden_ne : 1 + Real.sqrt (1 - d) ≠ 0 := by positivity
    have hsq : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt h1md
    have heta_eq : 2 * (Real.sqrt d - d / (1 + Real.sqrt (1 - d))) = s_real d := by
      unfold s_real b_kern
      field_simp [hden_ne]
      linear_combination -hsq
    rw [← heta_eq]
    exact Bmem_mul Bmem_two
      (Bmem_sub (Bmem_sqrtNonneg hd)
        (Bmem_div hd (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd)))))

theorem Bmem_KOdeArb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KOdeArb dB) (KOde_real d) := by
  have _ := hd0; have _ := hd1
  have hk_eq : KOde_real d = (1 - d) / (1 - Real.sqrt d / (1 + Real.sqrt (1 - d))) ^ 2 := by
    unfold KOde_real
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [if_neg h0]
  unfold KOdeArb
  by_cases heq : B.exactEq dB B.zero = true
  · rw [if_pos heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    have : KOde_real 0 = 1 := by unfold KOde_real; simp
    rw [this]; exact Bmem_one
  · rw [if_neg heq, hk_eq]
    exact Bmem_div (Bmem_sub Bmem_one hd)
      (Bmem_sq (Bmem_sub Bmem_one
        (Bmem_div (Bmem_sqrtNonneg hd)
          (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd))))))

theorem Bmem_dOverS2Arb {dB : B} {d : ℝ} (hd : Bmem dB d) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (dOverS2Arb dB) (dOverS2_real d) := by
  have _ := hd0; have _ := hd1
  unfold dOverS2Arb dOverS2_real
  by_cases heq : B.exactEq dB B.zero = true
  · rw [if_pos heq]
    have hd_zero : d = 0 := B.exactEq_sound heq hd Bmem_zero
    subst hd_zero
    simpa using Bmem_ofRat 1 4
  · rw [if_neg heq]
    exact Bmem_div Bmem_one
      (Bmem_mul Bmem_four
        (Bmem_sq (Bmem_sub Bmem_one
          (Bmem_div (Bmem_sqrtNonneg hd)
            (Bmem_add Bmem_one (Bmem_sqrtNonneg (Bmem_sub Bmem_one hd)))))))

theorem Bmem_psiVal {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (psiVal tB) (psi_kern t) := by
  have _ := ht0; have _ := ht1
  unfold psiVal psi_kern
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two Bmem_cL
  set sq := Real.sqrt (1 - t ^ 2)
  set beta := 2 - 2 * t / (1 + sq)
  set h := t * beta
  set lam := cL_real + h * (cU_real + cV_real * h)
  have hsq : Bmem (B.sqrt (B.sub B.one (B.sq tB))) sq :=
    Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq ht))
  have hden1 : Bmem (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))) (1 + sq) :=
    Bmem_add Bmem_one hsq
  have hbeta : Bmem (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))))) beta :=
    Bmem_sub Bmem_two (Bmem_div (Bmem_mul Bmem_two ht) hden1)
  have hh : Bmem (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB))))))) h :=
    Bmem_mul ht hbeta
  have hlam : Bmem (B.add cL (B.mul (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
      (B.add B.one (B.sqrt (B.sub B.one (B.sq tB)))))))
      (B.add cU (B.mul cV (B.mul tB (B.sub B.two (B.div (B.mul B.two tB)
        (B.add B.one (B.sqrt (B.sub B.one (B.sq tB))))))))))) lam :=
    Bmem_add Bmem_cL (Bmem_mul hh (Bmem_add Bmem_cU (Bmem_mul Bmem_cV hh)))
  have ht1B := Bmem_div (Bmem_mul htwoL (Bmem_add Bmem_two hbeta)) hden1
  have hb3B := Bmem_mul hbeta (Bmem_sq hbeta)
  have hb3_eq : beta * beta ^ 2 = beta ^ 3 := by ring
  rw [hb3_eq] at hb3B
  have ht2B := Bmem_mul hb3B (Bmem_add Bmem_cU (Bmem_mul Bmem_cV hh))
  have ht3B := Bmem_mul (Bmem_mul Bmem_two hbeta) (Bmem_sub (Bmem_mul htwoL hlam) Bmem_one)
  have hres := Bmem_div (Bmem_add (Bmem_sub ht1B ht2B) ht3B)
    (Bmem_add Bmem_one (Bmem_mul hh hlam))
  have heq : (((2 * cL_real) * (2 + beta)) / (1 + sq) - beta ^ 3 * (cU_real + cV_real * h) +
      (2 * beta) * ((2 * cL_real) * lam - 1)) / (1 + h * lam) =
      (2 * cL_real * (2 + beta) / (1 + sq) - beta ^ 3 * (cU_real + cV_real * h) +
        2 * beta * (2 * cL_real * lam - 1)) / (1 + h * lam) := by ring
  rwa [heq] at hres

theorem Bmem_gtildeVal {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (gtildeVal tB) (gtilde_kern t) := by
  unfold gtildeVal gtilde_kern
  have hpsi := Bmem_psiVal ht ht0 ht1
  have hsq := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq ht))
  have hinner := Bmem_sub
    (Bmem_add Bmem_cL (Bmem_div Bmem_one (Bmem_add Bmem_one hsq)))
    (Bmem_div (Bmem_mul ht hpsi) Bmem_four)
  have hres := Bmem_sub Bmem_four (Bmem_mul (Bmem_mul Bmem_four ht) hinner)
  have heq : 4 - (4 * t) * (cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4) =
      4 - 4 * t * (cL_real + 1 / (1 + Real.sqrt (1 - t ^ 2)) - t * psi_kern t / 4) := by ring
  rwa [heq] at hres

theorem Bmem_KdRArb {rB dB : B} {r d : ℝ} (hr : Bmem rB r) (hd : Bmem dB d)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KdRArb rB dB) (Kd_real d (r ^ 2) 1) := by
  have _ := hr1; have _ := hd0; have _ := hd1
  unfold KdRArb Kd_real
  dsimp only
  rw [mul_one, Real.sqrt_sq hr0, Real.sqrt_one]
  have hm := Bmem_add (Bmem_sq hr)
    (Bmem_mul (Bmem_mul hd (Bmem_sub Bmem_one hd)) (Bmem_sq (Bmem_sub Bmem_one (Bmem_sq hr))))
  have hsm := Bmem_sqrt hm
  have hd1 := Bmem_add hsm hr
  have hd2 := Bmem_add
    (Bmem_add (Bmem_sqrt (Bmem_add (Bmem_add (Bmem_sq hr) Bmem_one) (Bmem_mul Bmem_two hsm))) hr)
    Bmem_one
  exact Bmem_div Bmem_one (Bmem_mul hd1 hd2)

theorem Bmem_KdAbArb {aB bB dB : B} {a b d : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b) (hd : Bmem dB d)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    Bmem (KdAbArb aB bB dB) (Kd_real d a b) := by
  have _ := hab; have _ := hb1; have _ := hd0; have _ := hd1
  unfold KdAbArb Kd_real
  dsimp only
  rw [Real.sqrt_mul ha0]
  have hm := Bmem_add (Bmem_mul ha hb)
    (Bmem_mul (Bmem_mul hd (Bmem_sub Bmem_one hd)) (Bmem_sq (Bmem_sub hb ha)))
  have hsm := Bmem_sqrtNonneg hm
  have hsa := Bmem_sqrtNonneg ha
  have hsb := Bmem_sqrtNonneg hb
  have hd1 := Bmem_add hsm (Bmem_mul hsa hsb)
  have hd2 := Bmem_add
    (Bmem_add (Bmem_sqrtNonneg (Bmem_add (Bmem_add ha hb) (Bmem_mul Bmem_two hsm))) hsa)
    hsb
  exact Bmem_div Bmem_one (Bmem_mul hd1 hd2)

theorem GTaylor2_sound {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    HasJet2At G_kern (deriv G_kern) (deriv (deriv G_kern)) p (GTaylor2 pB) :=
  (G_kern_existsJet2At hp hp0 hp1).to_deriv

/-! ### Private Order-4 Jet Composition Helpers for `GTaylor4_sound` -/

private theorem ej4_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet4At (fun y => y) x (Jet4.var p) :=
  ⟨_, _, _, _, HasJet4At.var hx⟩

private theorem ej4_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) :
    ExistsJet4At (fun y => f y + g y) x (Jet4.add ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.add hb⟩

private theorem ej4_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : ExistsJet4At f x ja) :
    ExistsJet4At (fun y => sv * f y) x (Jet4.scale s ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.scale hs⟩

private theorem ej4_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (hs : Bmem s sv) (ha : ExistsJet4At f x ja) :
    ExistsJet4At (fun y => sv + f y) x (Jet4.addConst s ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.addConst hs⟩

private theorem ej4_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) :
    ExistsJet4At (fun y => f y * g y) x (Jet4.mul ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.mul hb⟩

private theorem ej4_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet4}
    (ha : ExistsJet4At f x ja) (hb : ExistsJet4At g x jb) (hg : g x ≠ 0) :
    ExistsJet4At (fun y => f y / g y) x (Jet4.div ja jb) := by
  rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
  exact ⟨_, _, _, _, ha.div hb hg⟩

private theorem ej4_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : ExistsJet4At f x ja) (hf : 0 < f x) :
    ExistsJet4At (fun y => Real.sqrt (f y)) x (Jet4.sqrt ja) := by
  rcases ha with ⟨_, _, _, _, ha⟩; exact ⟨_, _, _, _, ha.sqrt hf⟩

private theorem ej4_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet4}
    (ha : ExistsJet4At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet4At g x ja := by
  rwa [← funext hfg]

theorem GTaylor4_sound {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1) :
    HasJet4At G_kern (deriv G_kern) (deriv^[2] G_kern) (deriv^[3] G_kern) (deriv^[4] G_kern)
      p (GTaylor4 pB) := by
  apply ExistsJet4At.to_deriv
  unfold GTaylor4
  have hpj := ej4_var hp
  have hom_jet : HasJet4At (fun y => 1 - y) (fun _ => -1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      p ⟨B.sub B.one pB, B.neg B.one, B.zero, B.zero, B.zero⟩ :=
    ⟨Filter.Eventually.of_forall fun y => (hasDerivAt_id y).const_sub (1 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (-1 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (0 : ℝ),
      hasDerivAt_const p (0 : ℝ),
      Bmem_sub Bmem_one hp, Bmem_neg Bmem_one,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero⟩
  have hom : ExistsJet4At (fun y => 1 - y) p
      ⟨B.sub B.one pB, B.neg B.one, B.zero, B.zero, B.zero⟩ :=
    ⟨_, _, _, _, hom_jet⟩
  have hsp := ej4_sqrt hpj hp0
  have hsom := ej4_sqrt hom (by linarith)
  have hh : ExistsJet4At b_kern p _ := ej4_congr
    (ej4_scale Bmem_two (ej4_addConst (Bmem_neg Bmem_one) (ej4_add hsp hsom)))
    fun y => by unfold b_kern; ring
  have hh2 := ej4_mul hh hh
  have hlam : ExistsJet4At (fun y => lam_poly (b_kern y)) p _ := ej4_congr
    (ej4_addConst Bmem_cL (ej4_add (ej4_scale Bmem_cU hh) (ej4_scale Bmem_cV hh2)))
    fun y => by unfold lam_poly; ring
  have hden := ej4_addConst Bmem_one (ej4_mul hh hlam)
  have hden_ne : 1 + b_kern p * lam_poly (b_kern p) ≠ 0 := by
    linarith [den_G_ge_one hp0.le hp1.le]
  have hnum_jet : HasJet4At (fun y => 2 * y - 1) (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      p ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero, B.zero, B.zero⟩ :=
    ⟨Filter.Eventually.of_forall fun y =>
        (((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1).congr_deriv (by ring),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (2 : ℝ),
      Filter.Eventually.of_forall fun y => hasDerivAt_const y (0 : ℝ),
      hasDerivAt_const p (0 : ℝ),
      Bmem_sub (Bmem_mul Bmem_two hp) Bmem_one, Bmem_two,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero,
      by rw [zero_div]; exact Bmem_zero⟩
  have hnum : ExistsJet4At (fun y => 2 * y - 1) p
      ⟨B.sub (B.mul B.two pB) B.one, B.two, B.zero, B.zero, B.zero⟩ :=
    ⟨_, _, _, _, hnum_jet⟩
  have hfrac := ej4_div hnum hden hden_ne
  have hfac := ej4_addConst Bmem_one hfrac
  exact ej4_congr (ej4_mul hh hfac) fun y => by unfold G_kern; rfl

theorem psiJet_sound {tB : B} {t : ℝ} (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    let (pj0, pj1, pj2) := psiJet tB
    Bmem pj0 (psi_kern t) ∧ Bmem pj1 (deriv psi_kern t) ∧
    Bmem pj2 (deriv (deriv psi_kern) t) := by
  have hj := (psi_kern_existsJet2At ht ht0 (by linarith)).to_deriv
  have heq : psiJet tB =
      ((psiJetRaw tB).c0, (psiJetRaw tB).c1, B.mul B.two (psiJetRaw tB).c2) := rfl
  rw [heq]
  refine ⟨hj.mem0, hj.mem1, ?_⟩
  have h2 := Bmem_mul Bmem_two hj.mem2
  have hmul : 2 * (deriv (deriv psi_kern) t / 2) = deriv (deriv psi_kern) t := by ring
  rwa [hmul] at h2

theorem quadMinInterval_sound {q0B q1B q2B xLoB xHiB : B} {q0 q1 q2 xLo xHi x : ℝ}
    (hq0 : Bmem q0B q0) (hq1 : Bmem q1B q1) (hq2 : Bmem q2B q2)
    (hlo : Bmem xLoB xLo) (hhi : Bmem xHiB xHi)
    (hx : xLo ≤ x ∧ x ≤ xHi) :
    ∃ y : ℝ, Bmem (quadMinInterval q0B q1B q2B xLoB xHiB) y ∧
      y ≤ q0 + q1 * x + q2 * x ^ 2 := by
  unfold quadMinInterval
  set P := fun u : ℝ => q0 + u * (q1 + q2 * u)
  have hP_eq : ∀ u : ℝ, P u = q0 + q1 * u + q2 * u ^ 2 := fun u => by dsimp [P]; ring
  rw [← hP_eq x]
  have hvLo : Bmem (B.add q0B (B.mul xLoB (B.add q1B (B.mul q2B xLoB)))) (P xLo) :=
    Bmem_add hq0 (Bmem_mul hlo (Bmem_add hq1 (Bmem_mul hq2 hlo)))
  have hvHi : Bmem (B.add q0B (B.mul xHiB (B.add q1B (B.mul q2B xHiB)))) (P xHi) :=
    Bmem_add hq0 (Bmem_mul hhi (Bmem_add hq1 (Bmem_mul hq2 hhi)))
  set bestB := B.min (B.add q0B (B.mul xLoB (B.add q1B (B.mul q2B xLoB))))
                     (B.add q0B (B.mul xHiB (B.add q1B (B.mul q2B xHiB))))
  have hbest : Bmem bestB (min (P xLo) (P xHi)) := Bmem_min hvLo hvHi
  by_cases hpos : B.pos q2B = true
  · rw [if_pos hpos]
    have hq2_pos : 0 < q2 := B.pos_sound hpos hq2
    set xvB := B.div (B.neg q1B) (B.mul B.two q2B)
    set xv := -q1 / (2 * q2)
    have hxv : Bmem xvB xv := Bmem_div (Bmem_neg hq1) (Bmem_mul Bmem_two hq2)
    have hvert : ∀ u : ℝ, P u = (q0 - q1 ^ 2 / (4 * q2)) + q2 * (u - xv) ^ 2 := by
      intro u; dsimp [P, xv]; have : q2 ≠ 0 := hq2_pos.ne'; field_simp; ring
    by_cases hbor : bor (B.lt xvB xLoB) (B.lt xHiB xvB) = true
    · rw [if_pos hbor]
      refine ⟨min (P xLo) (P xHi), hbest, ?_⟩
      rcases bor_eq_true_iff.mp hbor with hlt1 | hlt2
      · have hxv_lt : xv < xLo := B.lt_sound hlt1 hxv hlo
        have hsq_le : (xLo - xv) ^ 2 ≤ (x - xv) ^ 2 := by nlinarith [hx.1]
        have hPle : P xLo ≤ P x := by rw [hvert xLo, hvert x]; nlinarith
        exact le_trans (min_le_left _ _) hPle
      · have hxv_gt : xHi < xv := B.lt_sound hlt2 hhi hxv
        have hsq_le : (xHi - xv) ^ 2 ≤ (x - xv) ^ 2 := by nlinarith [hx.2]
        have hPle : P xHi ≤ P x := by rw [hvert xHi, hvert x]; nlinarith
        exact le_trans (min_le_right _ _) hPle
    · rw [if_neg hbor]
      have hvtxB : Bmem (B.sub q0B (B.div (B.sq q1B) (B.mul B.four q2B)))
          (q0 - q1 ^ 2 / (4 * q2)) :=
        Bmem_sub hq0 (Bmem_div (Bmem_sq hq1) (Bmem_mul Bmem_four hq2))
      refine ⟨min (min (P xLo) (P xHi)) (q0 - q1 ^ 2 / (4 * q2)), Bmem_min hbest hvtxB, ?_⟩
      have hle : q0 - q1 ^ 2 / (4 * q2) ≤ P x := by
        rw [hvert x]; nlinarith [sq_nonneg (x - xv)]
      exact le_trans (min_le_right _ _) hle
  · rw [if_neg hpos]
    by_cases hnp : B.nonpos q2B = true
    · rw [if_pos hnp]
      have hq2_np : q2 ≤ 0 := B.nonpos_sound hnp hq2
      refine ⟨min (P xLo) (P xHi), hbest, ?_⟩
      rcases hx.1.eq_or_lt with rfl | hlt_lo
      · exact min_le_left _ _
      · rcases hx.2.eq_or_lt with rfl | hlt_hi
        · exact min_le_right _ _
        · by_contra hlt
          rw [not_le] at hlt
          have h1 : P x < P xLo := lt_of_lt_of_le hlt (min_le_left _ _)
          have h2 : P x < P xHi := lt_of_lt_of_le hlt (min_le_right _ _)
          have hid : (P x - P xLo) * (xHi - x) + (P x - P xHi) * (x - xLo) =
              (-q2) * (x - xLo) * (xHi - x) * (xHi - xLo) := by
            dsimp [P]; ring
          have hrhs_nn : 0 ≤ (-q2) * (x - xLo) * (xHi - x) * (xHi - xLo) := by
            have : 0 ≤ -q2 := by linarith
            have : 0 ≤ x - xLo := by linarith
            have : 0 ≤ xHi - x := by linarith
            have : 0 ≤ xHi - xLo := by linarith
            positivity
          have hlhs_neg : (P x - P xLo) * (xHi - x) + (P x - P xHi) * (x - xLo) < 0 := by
            nlinarith
          linarith
    · rw [if_neg hnp]
      have hxIv : Bmem (B.hull xLoB xHiB) x :=
        Bmem_hull hlo hhi
          ⟨le_trans (min_le_left _ _) hx.1, le_trans hx.2 (le_max_right _ _)⟩
      have hvIv : Bmem (B.add q0B (B.mul (B.hull xLoB xHiB)
          (B.add q1B (B.mul q2B (B.hull xLoB xHiB))))) (P x) :=
        Bmem_add hq0 (Bmem_mul hxIv (Bmem_add hq1 (Bmem_mul hq2 hxIv)))
      exact ⟨min (min (P xLo) (P xHi)) (P x), Bmem_min hbest hvIv, min_le_right _ _⟩

end YuHalf.Kernel

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Check0Eval`: Check 0 Pure-Core Verifier (Kernel Concavity & Monotonicity)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` only — zero Mathlib imports, zero external data).
Implements `check0All : Bool`, matching `run_check0()` in `refs/adel_090_1_gm/cert_yu_gm_arb.py`
(lines 561–654):
* **0a (`checkBands`)**: Contiguous rational band partition of `(0, 1/20]` across all 19 bands,
  with `1/2 < α < 1` and `0 < μ < Λ`.
* **0b (`checkConcavity`)**:
  - `w₀(t) > 0` and `1 - t² w₀(t) > 0` across 16 uniform subintervals of `[0, 1/4]`
    (certifying `-G''(p) > 0` on `(0, 1/16]` and `[15/16, 1)`).
  - `-G''(p) > 0` across `[1/16, 15/16]` via bounded-depth dyadic bisection (`B.midPt`).
* **0c (`checkGtildeDeriv`)**: `gtilde'(t) < 0` on `[0, 1/8]` (8 subintervals) and `gtilde(1/8) > 0`.
* **0d (`checkKOdeMono`)**: `f(t) > 0`, `f'(t) < 0`, and `d/dt [K_ode(t²)] > 0` on `[0, 1/4]`
  (16 subintervals), certifying strict monotonicity of `K_ode(d)` and `d / s(d)²` on `[0, 1/16]`.
* **0e (`checkCornerBounds`)**: Corner-constant sign conditions for Check 2 (`c_d0`, `c_t0_small`).
-/

namespace YuHalf.Cert.Check0Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval

/-! ## 0a. Exact Rational Band Partition Check -/

def checkBandWellFormed (b : BandSpec) : Bool :=
  band (Nat.blt 0 b.dLo.den)
    (band (Nat.blt 0 b.dHi.den)
      (band (Nat.blt 0 b.al.den)
        (band (Nat.blt 0 b.mu.den)
          (band (Nat.blt 0 b.lam.den)
            (band (decide (0 ≤ b.dLo.num))
              (band (decide (0 < b.mu.num))
                (band (decide (b.dLo.num * Int.ofNat b.dHi.den < b.dHi.num * Int.ofNat b.dLo.den))
                  (band (decide (Int.ofNat b.al.den < b.al.num * 2))
                    (band (decide (b.al.num < Int.ofNat b.al.den))
                      (decide (b.mu.num * Int.ofNat b.lam.den < b.lam.num * Int.ofNat b.mu.den)))))))))))

def checkBandChain : List BandSpec → Bool
  | [] => false
  | [b] =>
    band (checkBandWellFormed b)
      (decide (b.dHi.num * 20 = Int.ofNat b.dHi.den))
  | b1 :: b2 :: rest =>
    band (checkBandWellFormed b1)
      (band (decide (b1.dHi.num * Int.ofNat b2.dLo.den = b2.dLo.num * Int.ofNat b1.dHi.den))
        (checkBandChain (b2 :: rest)))

def checkBands : Bool :=
  match allBands with
  | [] => false
  | b0 :: _ =>
    band (decide (b0.dLo.num = 0)) (checkBandChain allBands)

/-! ## 0b. Global Strict Concavity `G''(p) < 0` on `(0, 1)` -/

def checkW0Loop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let (pj0, pj1, pj2) := psiJet tk
    let w0 := B.div
      (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
        (B.mul (B.sq tk) pj2))
      B.four
    let rem := B.sub B.one (B.mul (B.sq tk) w0)
    band (band (B.pos w0) (B.pos rem)) (checkW0Loop k)

def checkNegGppRec : Nat → B → B → Bool
  | 0, pa, pb => B.pos (B.neg (GJet (B.hull pa pb)).2.2)
  | fuel + 1, pa, pb =>
    let negGpp := B.neg (GJet (B.hull pa pb)).2.2
    bsel (B.pos negGpp) true
      (let pm := B.midPt pa pb
       band (checkNegGppRec fuel pa pm) (checkNegGppRec fuel pm pb))

def checkNegGppInteriorLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let pa := B.ofRat (Int.ofNat (Nat.add 4 k)) 64
    let pb := B.ofRat (Int.ofNat (Nat.add 5 k)) 64
    band (checkNegGppRec 6 pa pb) (checkNegGppInteriorLoop k)

def checkConcavity : Bool :=
  band (checkW0Loop 16) (checkNegGppInteriorLoop 56)

/-! ## 0c. Strict Monotonicity `gtilde'(t) < 0` on `[0, 1/8]` and `gtilde(1/8) > 0` -/

def checkGtildeDerivLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let (pj0, pj1, _) := psiJet tk
    let sq := B.sqrt (B.sub B.one (B.sq tk))
    let gtp := B.add
      (B.sub (B.neg fourL) (B.div B.four (B.mul sq (B.add B.one sq))))
      (B.add (B.mul (B.mul B.two tk) pj0) (B.mul (B.sq tk) pj1))
    band (B.negPred gtp) (checkGtildeDerivLoop k)

def checkGtilde : Bool :=
  band (checkGtildeDerivLoop 8) (B.pos (gtildeVal (B.ofRat 1 8)))

/-! ## 0d. Strict Monotonicity of `K_ode(t²)` and `d / s(d)²` on `t ∈ [0, 1/4]` -/

def j1Sqrt (a : B × B) : B × B :=
  let s := B.sqrt a.1
  (s, B.div a.2 (B.mul B.two s))

def j1Mul (a b : B × B) : B × B :=
  (B.mul a.1 b.1, B.add (B.mul a.2 b.1) (B.mul a.1 b.2))

def j1Div (a b : B × B) : B × B :=
  (B.div a.1 b.1, B.div (B.sub (B.mul a.2 b.1) (B.mul a.1 b.2)) (B.sq b.1))

def checkKOdeLoop : Nat → Bool
  | 0 => true
  | k + 1 =>
    let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
    let om : B × B := (B.sub B.one (B.sq tk), B.neg (B.mul B.two tk))
    let sq := j1Sqrt om
    let den1 : B × B := (B.add B.one sq.1, sq.2)
    let frac := j1Div (tk, B.one) den1
    let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
    let kodeJ := j1Div om (j1Mul f f)
    band (band (B.pos f.1) (band (B.negPred f.2) (B.pos kodeJ.2))) (checkKOdeLoop k)

/-! ## 0e. Corner-Constant Sign Conditions -/

def checkCornerBounds : Bool :=
  let cD0 := precomputeCornerConsts (B.ofRat 1 16) 8
  let cT0Small := precomputeCornerConsts (B.ofRat 1 64) 4
  band (B.pos cD0.w0Lo)
    (band (B.nonneg cD0.psiHi)
      (band (B.pos cD0.phi1Hi)
        (band (B.lt (B.mul B.two (B.mul cD0.cgHi (B.ofRat 1 16))) B.one)
          (B.pos (B.sub B.one (B.div cT0Small.cgHi (B.ofInt 64)))))))

/-- Master Check 0 certificate predicate. -/
def check0All : Bool :=
  band checkBands
    (band checkConcavity
      (band checkGtilde
        (band (checkKOdeLoop 16) checkCornerBounds)))

theorem check0All_true : check0All = true := by decide +kernel

end YuHalf.Cert.Check0Eval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Kernel.Check0`: Analytical Consequences of `check0All_true` (Proposition 3.2)

Connects the pure-core kernel certificate `YuHalf.Cert.Check0Eval.check0All_true` to `ℝ`:
1. Exact 19-band rational partition covering `d ∈ (0, 1/20]` (`ρ ∈ [9/10, 1)`).
2. Global strict concavity `G''(p) < 0` on `(0, 1)`, strict concavity of `G_kern` on `[0, 1]`,
   positivity `G_kern p > 0` on `(0, 1)`, strict decrease of `G_deriv1` on `[0, 1)`, and strict
   increase of `fSh_real` on `[0, 1]`.
3. Positivity and strict decrease of `gtilde_kern` on `[0, 1/8]`.
4. Strict increase of `KOde_real` and `dOverS2_real` on `[0, 1/16]` (`⊇ [0, 1/20]`).
5. Soundness of `GDerivPt`, `GDerivSafe`, `GValEncl`, `shEnclNonneg`, and `precomputeCornerConsts`.
-/

namespace YuHalf.Kernel

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval

/-! ## Unpacking `check0All_true` and Grid / Loop Helpers -/

private theorem check0_parts :
    checkBands = true ∧
    checkW0Loop 16 = true ∧
    checkNegGppInteriorLoop 56 = true ∧
    checkGtildeDerivLoop 8 = true ∧
    B.pos (gtildeVal (B.ofRat 1 8)) = true ∧
    checkKOdeLoop 16 = true ∧
    checkCornerBounds = true := by
  obtain ⟨h1, r1⟩ := band_eq_true_iff.mp check0All_true
  obtain ⟨h2, r2⟩ := band_eq_true_iff.mp r1
  obtain ⟨h2a, h2b⟩ := band_eq_true_iff.mp h2
  obtain ⟨h3, r3⟩ := band_eq_true_iff.mp r2
  obtain ⟨h3a, h3b⟩ := band_eq_true_iff.mp h3
  obtain ⟨h4, h5⟩ := band_eq_true_iff.mp r3
  exact ⟨h1, h2a, h2b, h3a, h3b, h4, h5⟩

private theorem nat_grid_cover (P : ℝ → Prop) (e : Nat → ℝ) {n : Nat} (hn : 0 < n)
    (hstep : ∀ k < n, ∀ x, e k ≤ x → x ≤ e (k + 1) → P x)
    {x : ℝ} (h0 : e 0 ≤ x) (hnx : x ≤ e n) : P x := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact hstep 0 Nat.zero_lt_one x h0 hnx
    · rcases le_total x (e (m + 1)) with hle | hge
      · exact ih (Nat.succ_pos m) (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) hle
      · exact hstep (m + 1) (Nat.lt_succ_self _) x hge hnx

private theorem Bmem_hull_rat64 (k : Nat) {t : ℝ}
    (hlo : (k : ℝ) / 64 ≤ t) (hhi : t ≤ ((k + 1 : Nat) : ℝ) / 64) :
    Bmem (B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)) t := by
  have ha : Bmem (B.ofRat (Int.ofNat k) 64) ((k : ℝ) / 64) := by
    simpa using Bmem_ofRat (Int.ofNat k) 64
  have hb : Bmem (B.ofRat (Int.ofNat (k + 1)) 64) (((k + 1 : Nat) : ℝ) / 64) := by
    simpa using Bmem_ofRat (Int.ofNat (k + 1)) 64
  exact Bmem_hull ha hb ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩

private theorem psiJet_sound_proj {tB : B} {t : ℝ}
    (ht : Bmem tB t) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Bmem (psiJet tB).1 (psi_kern t) ∧
    Bmem (psiJet tB).2.1 (deriv psi_kern t) ∧
    Bmem (psiJet tB).2.2 (deriv (deriv psi_kern) t) := by
  rcases hpj : psiJet tB with ⟨pj0, pj1, pj2⟩
  have h := psiJet_sound ht ht0 ht1
  rw [hpj] at h
  exact h

/-! ## 0a. Exact 19-Band Partition of `(0, 1/20]` -/

theorem allBands_length : allBands.length = 19 := rfl

private theorem checkBandWellFormed_unpack {b : BandSpec} (h : checkBandWellFormed b = true) :
    0 < b.dLo.den ∧ 0 < b.dHi.den ∧
    0 ≤ b.dLoR ∧ b.dLoR < b.dHiR ∧
    1 / 2 < b.alR ∧ b.alR < 1 ∧
    0 < b.muR ∧ b.muR < b.lamR := by
  unfold checkBandWellFormed at h
  obtain ⟨c1, r⟩ := band_eq_true_iff.mp h
  obtain ⟨c2, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c3, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c4, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c5, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c6, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c7, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c8, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c9, r⟩ := band_eq_true_iff.mp r
  obtain ⟨c10, c11⟩ := band_eq_true_iff.mp r
  have hdLo_den : 0 < b.dLo.den := Eq.mp Nat.blt_eq c1
  have hdHi_den : 0 < b.dHi.den := Eq.mp Nat.blt_eq c2
  have hal_den  : 0 < b.al.den  := Eq.mp Nat.blt_eq c3
  have hmu_den  : 0 < b.mu.den  := Eq.mp Nat.blt_eq c4
  have hlam_den : 0 < b.lam.den := Eq.mp Nat.blt_eq c5
  have hdLo_num : 0 ≤ b.dLo.num := of_decide_eq_true c6
  have hmu_num  : 0 < b.mu.num  := of_decide_eq_true c7
  have hd_lt    : b.dLo.num * Int.ofNat b.dHi.den < b.dHi.num * Int.ofNat b.dLo.den :=
    of_decide_eq_true c8
  have hal_gt   : Int.ofNat b.al.den < b.al.num * 2 := of_decide_eq_true c9
  have hal_lt   : b.al.num < Int.ofNat b.al.den := of_decide_eq_true c10
  have hmu_lt   : b.mu.num * Int.ofNat b.lam.den < b.lam.num * Int.ofNat b.mu.den :=
    of_decide_eq_true c11
  have hdLo_denR : (0 : ℝ) < b.dLo.den := Nat.cast_pos.mpr hdLo_den
  have hdHi_denR : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr hdHi_den
  have hal_denR  : (0 : ℝ) < b.al.den  := Nat.cast_pos.mpr hal_den
  have hmu_denR  : (0 : ℝ) < b.mu.den  := Nat.cast_pos.mpr hmu_den
  have hlam_denR : (0 : ℝ) < b.lam.den := Nat.cast_pos.mpr hlam_den
  refine ⟨hdLo_den, hdHi_den, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BandSpec.dLoR RatPair.toR
    exact div_nonneg (by exact_mod_cast hdLo_num) hdLo_denR.le
  · unfold BandSpec.dLoR BandSpec.dHiR RatPair.toR
    rw [div_lt_div_iff₀ hdLo_denR hdHi_denR]
    exact_mod_cast hd_lt
  · unfold BandSpec.alR RatPair.toR
    rw [div_lt_div_iff₀ (by positivity) hal_denR]
    have hal_gtR : (b.al.den : ℝ) < (b.al.num : ℝ) * 2 := by exact_mod_cast hal_gt
    linarith
  · unfold BandSpec.alR RatPair.toR
    rw [div_lt_one hal_denR]
    exact_mod_cast hal_lt
  · unfold BandSpec.muR RatPair.toR
    exact div_pos (by exact_mod_cast hmu_num) hmu_denR
  · unfold BandSpec.muR BandSpec.lamR RatPair.toR
    rw [div_lt_div_iff₀ hmu_denR hlam_denR]
    exact_mod_cast hmu_lt

private theorem checkBandChain_head_wf {b : BandSpec} {rest : List BandSpec}
    (h : checkBandChain (b :: rest) = true) : checkBandWellFormed b = true := by
  cases rest with
  | nil => exact (band_eq_true_iff.mp h).1
  | cons b2 rest' => exact (band_eq_true_iff.mp h).1

private theorem checkBandChain_valid :
    ∀ (l : List BandSpec), checkBandChain l = true → ∀ (i : Fin l.length), (l.get i).Valid
  | [], h, _ => Bool.noConfusion h
  | [b], h, ⟨0, _⟩ => by
    obtain ⟨hwf, hhi⟩ := band_eq_true_iff.mp h
    obtain ⟨_, hdHi_den, h1, h2, h3, h4, h5, h6⟩ := checkBandWellFormed_unpack hwf
    have hhi_eq : (b.dHi.num : ℝ) * 20 = (b.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hhi
    have hdHi_denR : (0 : ℝ) < b.dHi.den := Nat.cast_pos.mpr hdHi_den
    have hdHi_le : b.dHiR ≤ 1 / 20 := by
      unfold BandSpec.dHiR RatPair.toR
      have : (b.dHi.num : ℝ) / (b.dHi.den : ℝ) = 1 / 20 := by
        rw [div_eq_div_iff hdHi_denR.ne' (by norm_num)]; linarith
      linarith
    exact ⟨h1, h2, hdHi_le, h3, h4, h5, h6⟩
  | [b], _, ⟨n + 1, hi⟩ => absurd hi (by simp)
  | b1 :: b2 :: rest, h, i => by
    obtain ⟨hwf1, r1⟩ := band_eq_true_iff.mp h
    obtain ⟨hjoin, hchain⟩ := band_eq_true_iff.mp r1
    have ih := checkBandChain_valid (b2 :: rest) hchain
    rcases i with ⟨_ | k, hk⟩
    · obtain ⟨_, hdHi1_den, h1, h2, h3, h4, h5, h6⟩ := checkBandWellFormed_unpack hwf1
      have hwf2 := checkBandChain_head_wf hchain
      obtain ⟨hdLo2_den, _, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf2
      have hb2_valid : b2.Valid := ih ⟨0, Nat.succ_pos _⟩
      have hjoinR : (b1.dHi.num : ℝ) * (b2.dLo.den : ℝ) =
          (b2.dLo.num : ℝ) * (b1.dHi.den : ℝ) := by
        exact_mod_cast of_decide_eq_true hjoin
      have hdHi1_eq : b1.dHiR = b2.dLoR := by
        unfold BandSpec.dHiR BandSpec.dLoR RatPair.toR
        rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi1_den).ne' (Nat.cast_pos.mpr hdLo2_den).ne']
        exact hjoinR
      have hdHi1_le : b1.dHiR ≤ 1 / 20 := by
        linarith [hb2_valid.dLo_lt_dHi, hb2_valid.dHi_le_max, hdHi1_eq]
      exact ⟨h1, h2, hdHi1_le, h3, h4, h5, h6⟩
    · exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem band_valid (i : Fin 19) : (allBands.get (i.cast allBands_length.symm)).Valid := by
  have hb := check0_parts.1
  unfold checkBands at hb
  exact checkBandChain_valid allBands (band_eq_true_iff.mp hb).2 (i.cast allBands_length.symm)

private theorem checkBandChain_cover :
    ∀ (b1 : BandSpec) (rest : List BandSpec),
      checkBandChain (b1 :: rest) = true →
      ∀ {d : ℝ}, b1.dLoR ≤ d → d ≤ 1 / 20 →
        ∃ i : Fin (b1 :: rest).length,
          ((b1 :: rest).get i).dLoR ≤ d ∧ d ≤ ((b1 :: rest).get i).dHiR
  | b, [], h, d, hdLo, hdHi => by
    obtain ⟨hwf, hhi⟩ := band_eq_true_iff.mp h
    obtain ⟨_, hdHi_den, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf
    have hhi_eq : (b.dHi.num : ℝ) * 20 = (b.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hhi
    have hdHi_eq : b.dHiR = 1 / 20 := by
      unfold BandSpec.dHiR RatPair.toR
      rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi_den).ne' (by norm_num)]
      linarith
    exact ⟨⟨0, Nat.zero_lt_one⟩, hdLo, hdHi_eq ▸ hdHi⟩
  | b1, b2 :: rest, h, d, hdLo, hdHi => by
    obtain ⟨hwf1, r1⟩ := band_eq_true_iff.mp h
    obtain ⟨hjoin, hchain⟩ := band_eq_true_iff.mp r1
    obtain ⟨_, hdHi1_den, _, _, _, _, _, _⟩ := checkBandWellFormed_unpack hwf1
    obtain ⟨hdLo2_den, _, _, _, _, _, _, _⟩ :=
      checkBandWellFormed_unpack (checkBandChain_head_wf hchain)
    have hjoinR : (b1.dHi.num : ℝ) * (b2.dLo.den : ℝ) =
        (b2.dLo.num : ℝ) * (b1.dHi.den : ℝ) := by
      exact_mod_cast of_decide_eq_true hjoin
    have hdHi1_eq : b1.dHiR = b2.dLoR := by
      unfold BandSpec.dHiR BandSpec.dLoR RatPair.toR
      rw [div_eq_div_iff (Nat.cast_pos.mpr hdHi1_den).ne' (Nat.cast_pos.mpr hdLo2_den).ne']
      exact hjoinR
    rcases le_total d b1.dHiR with hle | hge
    · exact ⟨⟨0, Nat.succ_pos _⟩, hdLo, hle⟩
    · obtain ⟨j, hj1, hj2⟩ := checkBandChain_cover b2 rest hchain (hdHi1_eq ▸ hge) hdHi
      exact ⟨j.succ, hj1, hj2⟩

private theorem checkBands_list_cover (l : List BandSpec)
    (h : (match l with
      | [] => false
      | b0 :: _ => band (decide (b0.dLo.num = 0)) (checkBandChain l)) = true)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 20) :
    ∃ i : Fin l.length, (l.get i).dLoR ≤ d ∧ d ≤ (l.get i).dHiR := by
  cases l with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    obtain ⟨hd0_eq, hchain⟩ := band_eq_true_iff.mp h
    have hnum0 : b0.dLo.num = 0 := of_decide_eq_true hd0_eq
    have hdLo0 : b0.dLoR = 0 := by unfold BandSpec.dLoR RatPair.toR; simp [hnum0]
    exact checkBandChain_cover b0 rest hchain (hdLo0 ▸ hd0) hd1

theorem allBands_cover {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 20) :
    ∃ i : Fin 19,
      let b := allBands.get (i.cast allBands_length.symm)
      b.dLoR ≤ d ∧ d ≤ b.dHiR := by
  obtain ⟨j, hj1, hj2⟩ := checkBands_list_cover allBands check0_parts.1 hd0.le hd1
  refine ⟨j.cast allBands_length, ?_⟩
  have hcast : (j.cast allBands_length).cast allBands_length.symm = j := Fin.ext rfl
  rw [hcast]
  exact ⟨hj1, hj2⟩

/-! ## 0b. Global Strict Concavity of `G_kern` -/

private theorem checkW0Loop_step (n : Nat) (h : checkW0Loop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let pj := psiJet tk
      let w0 := B.div
        (B.add (B.add (B.mul B.three pj.1) (B.mul (B.mul B.five tk) pj.2.1))
          (B.mul (B.sq tk) pj.2.2))
        B.four
      let rem := B.sub B.one (B.mul (B.sq tk) w0)
      B.pos w0 = true ∧ B.pos rem = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkW0Loop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact band_eq_true_iff.mp hstep

theorem w0_pos_and_rem_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    0 < w0_kern t ∧ 0 < 1 - t ^ 2 * w0_kern t := by
  have hloop := checkW0Loop_step 16 check0_parts.2.1
  refine nat_grid_cover (fun x => 0 < w0_kern x ∧ 0 < 1 - x ^ 2 * w0_kern x)
    (fun k => (k : ℝ) / 64) (n := 16) (by omega) ?_
    (by push_cast; linarith) (by push_cast; linarith)
  intro k hk x hx0 hx1
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx0
  have hx_le34 : x ≤ 3 / 4 := by
    have hk1 : ((k + 1 : Nat) : ℝ) ≤ 16 := by exact_mod_cast hk
    linarith
  let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
  have htk : Bmem tk x := Bmem_hull_rat64 k hx0 hx1
  obtain ⟨hpj0, hpj1, hpj2⟩ := psiJet_sound_proj htk hx_nonneg hx_le34
  have hw0B : Bmem (B.div
      (B.add (B.add (B.mul B.three (psiJet tk).1)
        (B.mul (B.mul B.five tk) (psiJet tk).2.1))
        (B.mul (B.sq tk) (psiJet tk).2.2)) B.four) (w0_kern x) := by
    unfold w0_kern
    exact Bmem_div
      (Bmem_add
        (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five htk) hpj1))
        (Bmem_mul (Bmem_sq htk) hpj2))
      Bmem_four
  have hremB := Bmem_sub Bmem_one (Bmem_mul (Bmem_sq htk) hw0B)
  obtain ⟨hw0_pos, hrem_pos⟩ := hloop k hk
  exact ⟨B.pos_sound hw0_pos hw0B, B.pos_sound hrem_pos hremB⟩

private theorem mem2_mul_two {f f₁ f₂ : ℝ → ℝ} {p : ℝ} {j : Jet2}
    (hj : HasJet2At f f₁ f₂ p j) :
    Bmem (B.mul B.two j.c2) (f₂ p) := by
  have heq : f₂ p = 2 * (f₂ p / 2) := by ring
  rw [heq]
  exact Bmem_mul Bmem_two hj.mem2

private theorem GJet_def (p : B) :
    GJet p = (let j := GTaylor2 p; (j.c0, j.c1, B.mul B.two j.c2)) := by
  delta GJet; rfl

private theorem GJet_snd_snd (p : B) :
    (GJet p).2.2 = B.mul B.two (GTaylor2 p).c2 := by
  rcases h : GTaylor2 p with ⟨c0, c1, c2⟩
  rw [GJet_def, h]

private theorem GJet_d2_mem {qB : B} {p : ℝ}
    (hpB : Bmem qB p) (hp0 : 0 < p) (hp1 : p < 1) :
    Bmem (GJet qB).2.2 (deriv (deriv G_kern) p) := by
  have hm := mem2_mul_two (GTaylor2_sound hpB hp0 hp1)
  rw [GJet_snd_snd]
  exact hm

private theorem brecOn2_succ_apply {α β γ : Type} (k : Nat)
    (F : (t : Nat) → Nat.below (motive := fun _ => α → β → γ) t → α → β → γ)
    (a : α) (b : β) :
    Nat.brecOn (motive := fun _ => α → β → γ) (k + 1) F a b =
      F k.succ (Nat.brecOn.go k F) a b := rfl

private theorem negGpp_def (fuel : Nat) (pa pb : B) :
    checkNegGppRec fuel pa pb =
      Nat.brecOn (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f pa pb := by
  delta checkNegGppRec; rfl

private theorem negGpp_go_fst (fuel : Nat) (pa pb : B) :
    (Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pa pb =
      checkNegGppRec fuel pa pb := by
  delta checkNegGppRec; rfl

private theorem checkNegGppRec_zero_of_eq (pa pb : B) (b : Bool)
    (hb : B.pos (B.neg (GJet (B.hull pa pb)).2.2) = b) :
    checkNegGppRec 0 pa pb = b := by
  rw [negGpp_def]
  exact hb

private theorem checkNegGppRec_succ_of_eq (fuel : Nat) (pa pb : B) (b : Bool)
    (hb : B.pos (B.neg (GJet (B.hull pa pb)).2.2) = b) :
    checkNegGppRec (fuel + 1) pa pb =
      bsel b true
        (let pm := B.midPt pa pb
         band (checkNegGppRec fuel pa pm) (checkNegGppRec fuel pm pb)) := by
  rw [negGpp_def, brecOn2_succ_apply]
  change (let negGpp := B.neg (GJet (B.hull pa pb)).2.2
          bsel (B.pos negGpp) true
            (let pm := B.midPt pa pb
             band ((Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pa pm)
                  ((Nat.brecOn.go (motive := fun _ => B → B → Bool) fuel checkNegGppRec._f).1 pm pb))) = _
  dsimp only
  rw [hb, negGpp_go_fst, negGpp_go_fst]

private theorem checkNegGppRec_sound (fuel : Nat) :
    ∀ (pa pb : B) {p : ℝ},
      0 < p → p < 1 → pa.lbOf ≤ p → p ≤ pb.ubOf →
      checkNegGppRec fuel pa pb = true → deriv (deriv G_kern) p < 0 := by
  induction fuel with
  | zero =>
    intro pa pb p hp0 hp1 hlo hhi h
    cases hpos : B.pos (B.neg (GJet (B.hull pa pb)).2.2)
    · rw [checkNegGppRec_zero_of_eq pa pb false hpos] at h
      exact Bool.noConfusion h
    · have hm := GJet_d2_mem (Bmem_hull_Icc hlo hhi) hp0 hp1
      exact neg_pos.mp (B.pos_sound hpos (Bmem_neg hm))
  | succ f ih =>
    intro pa pb p hp0 hp1 hlo hhi h
    cases hpos : B.pos (B.neg (GJet (B.hull pa pb)).2.2)
    · rw [checkNegGppRec_succ_of_eq f pa pb false hpos, bsel_false] at h
      obtain ⟨hl, hr⟩ := band_eq_true_iff.mp h
      rcases B.midPt_split hlo hhi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih pa (B.midPt pa pb) hp0 hp1 h1 h2 hl
      · exact ih (B.midPt pa pb) pb hp0 hp1 h1 h2 hr
    · have hm := GJet_d2_mem (Bmem_hull_Icc hlo hhi) hp0 hp1
      exact neg_pos.mp (B.pos_sound hpos (Bmem_neg hm))

private theorem checkNegGppInteriorLoop_step (n : Nat) (h : checkNegGppInteriorLoop n = true) :
    ∀ k < n,
      checkNegGppRec 6
        (B.ofRat (Int.ofNat (Nat.add 4 k)) 64)
        (B.ofRat (Int.ofNat (Nat.add 5 k)) 64) = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkNegGppInteriorLoop] at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact hstep

theorem G_kern_d2_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv (deriv G_kern) p < 0 := by
  rcases le_or_gt p (1 / 16) with hle_lo | hgt_lo
  · set t := Real.sqrt p
    have ht0 : 0 < t := Real.sqrt_pos.mpr hp0
    have htsq : t ^ 2 = p := Real.sq_sqrt hp0.le
    have ht1 : t ≤ 1 / 4 := by nlinarith
    have hd := (G_deriv_corner_zero ht0 (by linarith)).2.1
    rw [htsq] at hd
    have hw0 := (w0_pos_and_rem_pos ht0.le ht1).1
    have hpos : 0 < w0_kern t / t := div_pos hw0 ht0
    linarith
  · rcases le_or_gt (15 / 16) p with hge_hi | hlt_hi
    · set t := Real.sqrt (1 - p)
      have h1mp0 : 0 < 1 - p := by linarith
      have ht0 : 0 < t := Real.sqrt_pos.mpr h1mp0
      have htsq : t ^ 2 = 1 - p := Real.sq_sqrt h1mp0.le
      have ht1 : t ≤ 1 / 4 := by nlinarith
      have hd := (G_deriv_corner_zero ht0 (by linarith)).2.2
      have hp_eq : 1 - t ^ 2 = p := by linarith
      have hrem := (w0_pos_and_rem_pos ht0.le ht1).2
      have hterm1 : 0 < (1 - t ^ 2 * w0_kern t) / t ^ 3 := div_pos hrem (pow_pos ht0 3)
      have hterm2 : 0 < p ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
      rw [hp_eq] at hd
      linarith
    · have hloop := checkNegGppInteriorLoop_step 56 check0_parts.2.2.1
      refine nat_grid_cover (fun x => deriv (deriv G_kern) x < 0)
        (fun k => ((4 + k : Nat) : ℝ) / 64) (n := 56) (by omega) ?_
        (by push_cast; linarith) (by push_cast; linarith)
      intro k hk x hx0 hx1
      have hx_pos : 0 < x := by
        have : (0 : ℝ) < ((4 + k : Nat) : ℝ) / 64 := by positivity
        linarith
      have hx_lt1 : x < 1 := by
        have hk1 : ((4 + (k + 1) : Nat) : ℝ) ≤ 60 := by exact_mod_cast (by omega : 4 + (k + 1) ≤ 60)
        linarith
      set pa := B.ofRat (Int.ofNat (Nat.add 4 k)) 64
      set pb := B.ofRat (Int.ofNat (Nat.add 5 k)) 64
      have hpa_mem := (Bmem_iff_Icc pa (((4 + k : Nat) : ℝ) / 64)).mp
        (by simpa [pa] using Bmem_ofRat (Int.ofNat (4 + k)) 64) (B.ofRat_ok _ _)
      have hk_eq : 4 + (k + 1) = 5 + k := by omega
      have hpb_mem := (Bmem_iff_Icc pb (((4 + (k + 1) : Nat) : ℝ) / 64)).mp
        (by rw [hk_eq]; simpa [pb] using Bmem_ofRat (Int.ofNat (5 + k)) 64) (B.ofRat_ok _ _)
      exact checkNegGppRec_sound 6 pa pb hx_pos hx_lt1
        (le_trans hpa_mem.1 hx0) (le_trans hx1 hpb_mem.2) (hloop k hk)

theorem G_kern_continuousOn : ContinuousOn G_kern (Set.Icc 0 1) := by
  have hb_cont : Continuous b_kern := by
    unfold b_kern
    exact continuous_const.mul
      ((Real.continuous_sqrt.add
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).sub continuous_const)
  have hlam_cont : Continuous (fun p => lam_poly (b_kern p)) := by
    unfold lam_poly
    exact (continuous_const.add (continuous_const.mul hb_cont)).add
      (continuous_const.mul (hb_cont.pow 2))
  have hden_cont : Continuous (fun p => 1 + b_kern p * lam_poly (b_kern p)) :=
    continuous_const.add (hb_cont.mul hlam_cont)
  have hnum_cont : Continuous (fun p : ℝ => 2 * p - 1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  unfold G_kern
  refine hb_cont.continuousOn.mul (continuousOn_const.add ?_)
  refine hnum_cont.continuousOn.div hden_cont.continuousOn ?_
  intro p hp
  linarith [den_G_ge_one hp.1 hp.2]

theorem G_kern_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) G_kern := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) G_kern_continuousOn
  intro p hp
  rw [interior_Icc] at hp
  exact G_kern_d2_neg hp.1 hp.2

theorem G_kern_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < G_kern p := by
  have h := G_kern_strictConcaveOn.2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    zero_ne_one (sub_pos.mpr hp1) hp0 (by ring)
  simpa [smul_eq_mul, G_kern_zero, G_kern_one] using h

theorem G_kern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G_kern p := by
  rcases hp0.eq_or_lt with rfl | h0
  · simp [G_kern_zero]
  · rcases hp1.eq_or_lt with rfl | h1
    · simp [G_kern_one]
    · exact (G_kern_pos h0 h1).le

/-! ### Smoothness of `psi_kern` on `[0, 1)` for `G_deriv1` and `gtilde_kern` -/

private theorem c0_ej2_var {p : B} {x : ℝ} (hx : Bmem p x) :
    ExistsJet2At (fun y => y) x (Jet2.var p) :=
  ⟨_, _, HasJet2At.var hx⟩

private theorem c0_ej2_add {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y + g y) x (Jet2.add ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.add hb⟩

private theorem c0_ej2_neg {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => -f y) x (Jet2.neg ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.neg⟩

private theorem c0_ej2_sub {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y - g y) x (Jet2.sub ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.sub hb⟩

private theorem c0_ej2_scale {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv * f y) x (Jet2.scale s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.scale hs⟩

private theorem c0_ej2_addConst {s : B} {sv : ℝ} {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (hs : Bmem s sv) (ha : ExistsJet2At f x ja) :
    ExistsJet2At (fun y => sv + f y) x (Jet2.addConst s ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.addConst hs⟩

private theorem c0_ej2_mul {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) :
    ExistsJet2At (fun y => f y * g y) x (Jet2.mul ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.mul hb⟩

private theorem c0_ej2_div {f g : ℝ → ℝ} {x : ℝ} {ja jb : Jet2}
    (ha : ExistsJet2At f x ja) (hb : ExistsJet2At g x jb) (hg : g x ≠ 0) :
    ExistsJet2At (fun y => f y / g y) x (Jet2.div ja jb) := by
  rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; exact ⟨_, _, ha.div hb hg⟩

private theorem c0_ej2_sqrt {f : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hf : 0 < f x) :
    ExistsJet2At (fun y => Real.sqrt (f y)) x (Jet2.sqrt ja) := by
  rcases ha with ⟨_, _, ha⟩; exact ⟨_, _, ha.sqrt hf⟩

private theorem c0_ej2_congr {f g : ℝ → ℝ} {x : ℝ} {ja : Jet2}
    (ha : ExistsJet2At f x ja) (hfg : ∀ y, f y = g y) :
    ExistsJet2At g x ja := by
  rwa [← funext hfg]

private theorem psi_kern_derivs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt psi_kern (deriv psi_kern t) t ∧
    HasDerivAt (deriv psi_kern) (deriv (deriv psi_kern) t) t := by
  set tB : B := ⟨0, 0, false⟩
  have ht : Bmem tB t := fun h => Bool.noConfusion h
  have htwoL : Bmem twoL (2 * cL_real) := Bmem_mul Bmem_two Bmem_cL
  have htj := c0_ej2_var ht
  have hom : ExistsJet2At (fun y => 1 - y ^ 2) t
      ⟨B.sub B.one (B.sq tB), B.neg (B.mul B.two tB), B.neg B.one⟩ :=
    ⟨fun y => -(2 * y), fun _ => -2,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring),
      (((hasDerivAt_id t).const_mul (2 : ℝ)).fun_neg).congr_deriv (by ring),
      Bmem_sub Bmem_one (Bmem_sq ht),
      Bmem_neg (Bmem_mul Bmem_two ht),
      by norm_num; exact Bmem_neg Bmem_one⟩
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq := c0_ej2_sqrt hom h1mt2_pos
  have hden1 := c0_ej2_addConst Bmem_one hsq
  have hden1_ne : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
  have h2t : ExistsJet2At (fun y => 2 * y) t ⟨B.mul B.two tB, B.two, B.zero⟩ :=
    ⟨fun _ => 2, fun _ => 0,
      Filter.Eventually.of_forall fun y =>
        ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring),
      hasDerivAt_const t (2 : ℝ),
      Bmem_mul Bmem_two ht, Bmem_two, by rw [zero_div]; exact Bmem_zero⟩
  have hfrac1 := c0_ej2_div h2t hden1 hden1_ne
  have hbeta := c0_ej2_addConst Bmem_two (c0_ej2_neg hfrac1)
  have hh := c0_ej2_mul htj hbeta
  have hh2 := c0_ej2_mul hh hh
  have hlam := c0_ej2_addConst Bmem_cL (c0_ej2_add (c0_ej2_scale Bmem_cU hh) (c0_ej2_scale Bmem_cV hh2))
  have ht1' := c0_ej2_div (c0_ej2_scale htwoL (c0_ej2_addConst Bmem_two hbeta)) hden1 hden1_ne
  have hb3 := c0_ej2_mul (c0_ej2_mul hbeta hbeta) hbeta
  have ht2 := c0_ej2_mul hb3 (c0_ej2_addConst Bmem_cU (c0_ej2_scale Bmem_cV hh))
  have ht3 := c0_ej2_mul (c0_ej2_scale Bmem_two hbeta)
    (c0_ej2_addConst (Bmem_neg Bmem_one) (c0_ej2_scale htwoL hlam))
  have hnum := c0_ej2_add (c0_ej2_sub ht1' ht2) ht3
  have hhl := c0_ej2_mul hh hlam
  have hden2_ne :
      1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
        (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
          cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
            (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) ≠ 0 := by
    set hval := t * (2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)))
    have hbeta_nonneg : 0 ≤ 2 - 2 * t / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hden_gt : 1 < 1 + Real.sqrt (1 - t ^ 2) := by
        linarith [Real.sqrt_pos.mpr h1mt2_pos]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have hh_nonneg : 0 ≤ hval := mul_nonneg ht0 hbeta_nonneg
    have hrewrite :
        1 + (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
          (cL_real + (cU_real * (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) +
            cV_real * ((t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2))))) *
              (t * (2 + -(2 * t / (1 + Real.sqrt (1 - t ^ 2)))))))) =
        1 + hval * lam_poly hval := by
      unfold lam_poly; dsimp [hval]; ring
    rw [hrewrite]
    have hl := lam_poly_pos hval
    nlinarith
  have hex : ExistsJet2At psi_kern t _ :=
    c0_ej2_congr (c0_ej2_div hnum (c0_ej2_addConst Bmem_one hhl) hden2_ne) fun y => by
      unfold psi_kern
      dsimp only
      congr 1 <;> ring
  have hj := hex.to_deriv
  exact ⟨hj.deriv1.self_of_nhds, hj.deriv2⟩

private theorem deriv_G_strictAntiOn_Ioo : StrictAntiOn (deriv G_kern) (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro p hp
    have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp.1 hp.2
    exact hj.deriv2.continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    exact G_kern_d2_neg hp.1 hp.2

private theorem deriv_G_lt_fourL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv G_kern p < 4 * cL_real := by
  have hsmall : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 16 → deriv G_kern q < 4 * cL_real := by
    intro q hq0 hq1
    set F := fun z : ℝ => (3 * z * psi_kern z + z ^ 2 * deriv psi_kern z) / 2
    have hF_deriv : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt F (2 * w0_kern z) z := by
      intro z hz
      obtain ⟨hd1, hd2⟩ := psi_kern_derivs hz.1 (by linarith [hz.2])
      have hlin : HasDerivAt (fun u : ℝ => 3 * u) 3 z :=
        ((hasDerivAt_id z).const_mul (3 : ℝ)).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * z) z :=
        (hasDerivAt_pow 2 z).congr_deriv (by ring)
      exact (((hlin.fun_mul hd1).fun_add (hp2.fun_mul hd2)).div_const 2).congr_deriv (by
        unfold w0_kern; ring)
    have hF_mono : StrictMonoOn F (Set.Icc 0 (1 / 4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4))
      · exact fun z hz => (hF_deriv z hz).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hF_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
        have hw0 := (w0_pos_and_rem_pos hz.1.le hz.2.le).1
        linarith
    set t := Real.sqrt q
    have ht0 : 0 < t := Real.sqrt_pos.mpr hq0
    have htsq : t ^ 2 = q := Real.sq_sqrt hq0.le
    have ht1 : t ≤ 1 / 4 := by nlinarith
    have hFt_pos : 0 < F t := by
      have hF0 : F 0 = 0 := by dsimp [F]; ring
      rw [← hF0]
      exact hF_mono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
    have hd := (G_deriv_corner_zero ht0 (by linarith)).1
    rw [htsq] at hd
    have hF_eq : t * phi1_kern t = F t := by unfold phi1_kern; dsimp [F]; ring
    linarith
  rcases le_or_gt p (1 / 16) with hle | hgt
  · exact hsmall hp0 hle
  · have h1 : deriv G_kern p < deriv G_kern (1 / 16) :=
      deriv_G_strictAntiOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨hp0, hp1⟩ hgt
    have h2 : deriv G_kern (1 / 16) < 4 * cL_real :=
      hsmall (by norm_num) le_rfl
    linarith

theorem G_deriv1_strictAntiOn : StrictAntiOn G_deriv1 (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hxy
  unfold G_deriv1
  rw [if_neg hy_pos.ne']
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · rw [if_pos rfl]
    exact deriv_G_lt_fourL hy_pos hy.2
  · rw [if_neg hx_pos.ne']
    exact deriv_G_strictAntiOn_Ioo ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ hxy

theorem fSh_real_strictMonoOn : StrictMonoOn fSh_real (Set.Icc 0 1) := by
  have hcL_pos : (0 : ℝ) < 4 * cL_real := by unfold cL_real; norm_num
  have hcont : ContinuousOn fSh_real (Set.Icc 0 1) := by
    unfold fSh_real
    exact continuousOn_id.sub (G_kern_continuousOn.div_const (4 * cL_real))
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro p hp
  rw [interior_Icc] at hp
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp.1 hp.2
  have hd : HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p :=
    (hasDerivAt_id p).fun_sub (hj.deriv1.self_of_nhds.div_const (4 * cL_real))
  rw [hd.deriv]
  have hlt : deriv G_kern p < 4 * cL_real := deriv_G_lt_fourL hp.1 hp.2
  have hdiv : deriv G_kern p / (4 * cL_real) < 1 := (div_lt_one hcL_pos).mpr hlt
  linarith

/-! ## 0c & 0d. Monotonicity of `gtilde_kern`, `KOde_real`, and `dOverS2_real` -/

private theorem checkGtildeDerivLoop_step (n : Nat) (h : checkGtildeDerivLoop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let pj := psiJet tk
      let sq := B.sqrt (B.sub B.one (B.sq tk))
      let gtp := B.add
        (B.sub (B.neg fourL) (B.div B.four (B.mul sq (B.add B.one sq))))
        (B.add (B.mul (B.mul B.two tk) pj.1) (B.mul (B.sq tk) pj.2.1))
      B.negPred gtp = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkGtildeDerivLoop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · exact hstep

private theorem gtilde_hasDerivAt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) :
    let sq := Real.sqrt (1 - t ^ 2)
    HasDerivAt gtilde_kern
      ((-(4 * cL_real) - 4 / (sq * (1 + sq))) +
        ((2 * t) * psi_kern t + t ^ 2 * deriv psi_kern t)) t := by
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  set sq := Real.sqrt (1 - t ^ 2)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr h1mt2_pos
  have hsq_ne : sq ≠ 0 := hsq_pos.ne'
  have hden_ne : 1 + sq ≠ 0 := by positivity
  have hsq2 : sq ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2_pos.le
  obtain ⟨hdPsi, _⟩ := psi_kern_derivs ht0 (by linarith)
  have hom : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * t)) t :=
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hd_sq : HasDerivAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) (-(2 * t) / (2 * sq)) t :=
    hom.sqrt h1mt2_pos.ne'
  have hd_den : HasDerivAt (fun y : ℝ => 1 + Real.sqrt (1 - y ^ 2)) (-(2 * t) / (2 * sq)) t :=
    hd_sq.const_add (1 : ℝ)
  have hd_4t : HasDerivAt (fun y : ℝ => 4 * y) 4 t :=
    ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (by ring)
  have hd_frac : HasDerivAt (fun y : ℝ => 4 * y / (1 + Real.sqrt (1 - y ^ 2)))
      (4 / (sq * (1 + sq))) t := by
    have hraw := hd_4t.fun_div hd_den hden_ne
    have heq : (4 * (1 + sq) - 4 * t * (-(2 * t) / (2 * sq))) / (1 + sq) ^ 2 =
        4 / (sq * (1 + sq)) := by
      field_simp [hsq_ne, hden_ne]
      linear_combination hsq2
    exact hraw.congr_deriv heq
  have hd_lin : HasDerivAt (fun y : ℝ => 4 - 4 * cL_real * y) (-(4 * cL_real)) t :=
    (((hasDerivAt_id t).const_mul (4 * cL_real)).const_sub (4 : ℝ)).congr_deriv (by ring)
  have hd_prod : HasDerivAt (fun y : ℝ => y ^ 2 * psi_kern y)
      ((2 * t) * psi_kern t + t ^ 2 * deriv psi_kern t) t := by
    have hp2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    exact hp2.fun_mul hdPsi
  have hsum := (hd_lin.fun_sub hd_frac).fun_add hd_prod
  have hfun_eq : (fun y : ℝ => (4 - 4 * cL_real * y - 4 * y / (1 + Real.sqrt (1 - y ^ 2))) +
      y ^ 2 * psi_kern y) = gtilde_kern := by
    funext y; unfold gtilde_kern; ring
  dsimp only
  rwa [hfun_eq] at hsum

private theorem gtilde_strictAntiOn_aux : StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8)) := by
  have hloop := checkGtildeDerivLoop_step 8 check0_parts.2.2.2.1
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 8))
  · exact fun t ht => (gtilde_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(gtilde_hasDerivAt ht.1.le ht.2.le).deriv]
    refine nat_grid_cover
      (fun x => (-(4 * cL_real) - 4 / (Real.sqrt (1 - x ^ 2) * (1 + Real.sqrt (1 - x ^ 2)))) +
        ((2 * x) * psi_kern x + x ^ 2 * deriv psi_kern x) < 0)
      (fun k => (k : ℝ) / 64) (n := 8) (by omega) ?_
      (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    intro k hk x hx0 hx1
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx0
    have hx_le34 : x ≤ 3 / 4 := by
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ 8 := by exact_mod_cast hk
      linarith
    have htk := Bmem_hull_rat64 k hx0 hx1
    obtain ⟨hpj0, hpj1, _⟩ := psiJet_sound_proj htk hx_nn hx_le34
    have hsq := Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq htk))
    have hgtp := Bmem_add
      (Bmem_sub (Bmem_neg hfourL) (Bmem_div Bmem_four (Bmem_mul hsq (Bmem_add Bmem_one hsq))))
      (Bmem_add (Bmem_mul (Bmem_mul Bmem_two htk) hpj0) (Bmem_mul (Bmem_sq htk) hpj1))
    exact B.negPred_sound (hloop k hk) hgtp

theorem gtilde_pos_on {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 8) : 0 < gtilde_kern t := by
  have hpos_end : 0 < gtilde_kern (1 / 8) := by
    have hb18 : Bmem (B.ofRat 1 8) ((1 : ℝ) / 8) := by simpa using Bmem_ofRat 1 8
    exact B.pos_sound check0_parts.2.2.2.2.1
      (Bmem_gtildeVal hb18 (by norm_num) (by norm_num))
  rcases ht1.eq_or_lt with rfl | hlt
  · exact hpos_end
  · exact lt_trans hpos_end (gtilde_strictAntiOn_aux ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ hlt)

theorem gtilde_strictAntiOn : StrictAntiOn gtilde_kern (Set.Icc 0 (1 / 8)) :=
  gtilde_strictAntiOn_aux

/-! ### 1-Jet Helpers for `checkKOdeLoop` -/

private structure HasJet1At (f : ℝ → ℝ) (f' : ℝ) (t : ℝ) (j : B × B) : Prop where
  deriv1 : HasDerivAt f f' t
  mem0   : Bmem j.1 (f t)
  mem1   : Bmem j.2 f'

private theorem j1Sqrt_sound {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (ha : HasJet1At f f' t a) (hf : 0 < f t) :
    HasJet1At (fun y => Real.sqrt (f y)) (f' / (2 * Real.sqrt (f t))) t (j1Sqrt a) :=
  ⟨ha.deriv1.sqrt hf.ne', Bmem_sqrt ha.mem0,
    Bmem_div ha.mem1 (Bmem_mul Bmem_two (Bmem_sqrt ha.mem0))⟩

private theorem j1Mul_sound {f g : ℝ → ℝ} {f' g' t : ℝ} {a b : B × B}
    (ha : HasJet1At f f' t a) (hb : HasJet1At g g' t b) :
    HasJet1At (fun y => f y * g y) (f' * g t + f t * g') t (j1Mul a b) :=
  ⟨ha.deriv1.fun_mul hb.deriv1, Bmem_mul ha.mem0 hb.mem0,
    Bmem_add (Bmem_mul ha.mem1 hb.mem0) (Bmem_mul ha.mem0 hb.mem1)⟩

private theorem j1Div_sound {f g : ℝ → ℝ} {f' g' t : ℝ} {a b : B × B}
    (ha : HasJet1At f f' t a) (hb : HasJet1At g g' t b) (hg : g t ≠ 0) :
    HasJet1At (fun y => f y / g y) ((f' * g t - f t * g') / (g t) ^ 2) t (j1Div a b) :=
  ⟨ha.deriv1.fun_div hb.deriv1 hg, Bmem_div ha.mem0 hb.mem0,
    Bmem_div (Bmem_sub (Bmem_mul ha.mem1 hb.mem0) (Bmem_mul ha.mem0 hb.mem1))
      (Bmem_sq hb.mem0)⟩

private theorem j1ConstAdd_sound {c : ℝ} {cB : B} {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (hc : Bmem cB c) (ha : HasJet1At f f' t a) :
    HasJet1At (fun y => c + f y) f' t (B.add cB a.1, a.2) :=
  ⟨ha.deriv1.const_add c, Bmem_add hc ha.mem0, ha.mem1⟩

private theorem j1ConstSub_sound {c : ℝ} {cB : B} {f : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (hc : Bmem cB c) (ha : HasJet1At f f' t a) :
    HasJet1At (fun y => c - f y) (-f') t (B.sub cB a.1, B.neg a.2) :=
  ⟨ha.deriv1.const_sub c, Bmem_sub hc ha.mem0, Bmem_neg ha.mem1⟩

private theorem j1Congr_fun {f₁ f₂ : ℝ → ℝ} {f' t : ℝ} {a : B × B}
    (ha : HasJet1At f₁ f' t a) (h : f₁ = f₂) :
    HasJet1At f₂ f' t a :=
  h ▸ ha

private theorem checkKOdeLoop_step (n : Nat) (h : checkKOdeLoop n = true) :
    ∀ k < n,
      let tk := B.hull (B.ofRat (Int.ofNat k) 64) (B.ofRat (Int.ofNat (k + 1)) 64)
      let om : B × B := (B.sub B.one (B.sq tk), B.neg (B.mul B.two tk))
      let sq := j1Sqrt om
      let den1 : B × B := (B.add B.one sq.1, sq.2)
      let frac := j1Div (tk, B.one) den1
      let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
      let kodeJ := j1Div om (j1Mul f f)
      B.pos f.1 = true ∧ B.negPred f.2 = true ∧ B.pos kodeJ.2 = true := by
  induction n with
  | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    rw [checkKOdeLoop] at h
    dsimp only at h
    obtain ⟨hstep, hrest⟩ := band_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hrest k hlt
    · obtain ⟨hf1, hrest'⟩ := band_eq_true_iff.mp hstep
      obtain ⟨hf2, hkode⟩ := band_eq_true_iff.mp hrest'
      exact ⟨hf1, hf2, hkode⟩

private noncomputable def f_kode (t : ℝ) : ℝ :=
  1 - t / (1 + Real.sqrt (1 - t ^ 2))

private noncomputable def K_kode_t (t : ℝ) : ℝ :=
  (1 - t ^ 2) / (f_kode t * f_kode t)

private theorem kode_aux_props :
    (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < f_kode t) ∧
    StrictAntiOn f_kode (Set.Icc 0 (1 / 4)) ∧
    StrictMonoOn K_kode_t (Set.Icc 0 (1 / 4)) := by
  have hf_pos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < f_kode t := by
    intro t ht
    unfold f_kode
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hden_gt1 : 1 < 1 + Real.sqrt (1 - t ^ 2) := by linarith [Real.sqrt_pos.mpr h1mt2]
    have hlt : t / (1 + Real.sqrt (1 - t ^ 2)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [ht.2])
    linarith
  have hjet_all : ∀ {tB : B} {t : ℝ}, Bmem tB t → 0 ≤ t → t ≤ 1 / 4 →
      let om : B × B := (B.sub B.one (B.sq tB), B.neg (B.mul B.two tB))
      let sq := j1Sqrt om
      let den1 : B × B := (B.add B.one sq.1, sq.2)
      let frac := j1Div (tB, B.one) den1
      let f : B × B := (B.sub B.one frac.1, B.neg frac.2)
      let kodeJ := j1Div om (j1Mul f f)
      ∃ f' k', HasJet1At f_kode f' t f ∧ HasJet1At K_kode_t k' t kodeJ := by
    intro tB t ht ht0 ht1 om sq den1 frac f kodeJ
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hom : HasJet1At (fun y => 1 - y ^ 2) (-(2 * t)) t om :=
      ⟨((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring),
        Bmem_sub Bmem_one (Bmem_sq ht), Bmem_neg (Bmem_mul Bmem_two ht)⟩
    have hsq := j1Sqrt_sound hom h1mt2
    have hden1 := j1ConstAdd_sound Bmem_one hsq
    have hvar : HasJet1At (fun y => y) 1 t (tB, B.one) :=
      ⟨hasDerivAt_id t, ht, Bmem_one⟩
    have hfrac := j1Div_sound hvar hden1 (by positivity)
    have hf := j1Congr_fun (j1ConstSub_sound Bmem_one hfrac) (rfl : _ = f_kode)
    have hff := j1Mul_sound hf hf
    have hff_ne : f_kode t * f_kode t ≠ 0 :=
      (mul_pos (hf_pos t ⟨ht0, ht1⟩) (hf_pos t ⟨ht0, ht1⟩)).ne'
    have hkode := j1Congr_fun (j1Div_sound hom hff hff_ne) (rfl : _ = K_kode_t)
    exact ⟨_, _, hf, hkode⟩
  have hloop := checkKOdeLoop_step 16 check0_parts.2.2.2.2.2.1
  have hsign : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      deriv f_kode x < 0 ∧ 0 < deriv K_kode_t x := by
    intro x hx0 hx1
    refine nat_grid_cover (fun u => deriv f_kode u < 0 ∧ 0 < deriv K_kode_t u)
      (fun k => (k : ℝ) / 64) (n := 16) (by omega) ?_
      (by push_cast; linarith) (by push_cast; linarith)
    intro k hk u hu0 hu1
    have hu_nn : 0 ≤ u := le_trans (by positivity) hu0
    have hu_le14 : u ≤ 1 / 4 := by
      have hk1 : ((k + 1 : Nat) : ℝ) ≤ 16 := by exact_mod_cast hk
      linarith
    have htk := Bmem_hull_rat64 k hu0 hu1
    obtain ⟨f', k', hfJ, hkJ⟩ := hjet_all htk hu_nn hu_le14
    obtain ⟨_, hneg_f, hpos_k⟩ := hloop k hk
    rw [hfJ.deriv1.deriv, hkJ.deriv1.deriv]
    exact ⟨B.negPred_sound hneg_f hfJ.mem1, B.pos_sound hpos_k hkJ.mem1⟩
  have hf_cont : ContinuousOn f_kode (Set.Icc 0 (1 / 4)) := by
    intro t ht
    obtain ⟨_, _, hfJ, _⟩ :=
      hjet_all (tB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) ht.1 ht.2
    exact hfJ.deriv1.continuousAt.continuousWithinAt
  have hk_cont : ContinuousOn K_kode_t (Set.Icc 0 (1 / 4)) := by
    intro t ht
    obtain ⟨_, _, _, hkJ⟩ :=
      hjet_all (tB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) ht.1 ht.2
    exact hkJ.deriv1.continuousAt.continuousWithinAt
  refine ⟨hf_pos, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 4)) hf_cont
    intro t ht; rw [interior_Icc] at ht; exact (hsign t ht.1.le ht.2.le).1
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4)) hk_cont
    intro t ht; rw [interior_Icc] at ht; exact (hsign t ht.1.le ht.2.le).2

theorem KOde_strictMonoOn : StrictMonoOn KOde_real (Set.Icc 0 (1 / 16)) := by
  intro d1 hd1 d2 hd2 hlt
  have hk_eq : ∀ {d : ℝ}, 0 ≤ d → KOde_real d = K_kode_t (Real.sqrt d) := by
    intro d hd0
    unfold KOde_real K_kode_t f_kode
    rw [Real.sq_sqrt hd0, sq]
    by_cases h0 : d = 0
    · subst h0; simp
    · rw [if_neg h0]
  rw [hk_eq hd1.1, hk_eq hd2.1]
  have ht1_0 : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg d1
  have ht2_0 : 0 ≤ Real.sqrt d2 := Real.sqrt_nonneg d2
  have ht1_1 : Real.sqrt d1 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd1.1; nlinarith [hd1.2]
  have ht2_1 : Real.sqrt d2 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd2.1; nlinarith [hd2.2]
  exact kode_aux_props.2.2 ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ (Real.sqrt_lt_sqrt hd1.1 hlt)

theorem KOde_ge_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16) : 1 ≤ KOde_real d := by
  rcases hd0.eq_or_lt with rfl | hpos
  · simp [KOde_real]
  · have h0 : KOde_real 0 = 1 := by simp [KOde_real]
    rw [← h0]
    exact (KOde_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hd0, hd1⟩ hpos).le

theorem dOverS2_strictMonoOn : StrictMonoOn dOverS2_real (Set.Icc 0 (1 / 16)) := by
  intro d1 hd1 d2 hd2 hlt
  have hd_eq : ∀ {d : ℝ}, 0 ≤ d → dOverS2_real d = 1 / (4 * (f_kode (Real.sqrt d)) ^ 2) := by
    intro d hd0
    unfold dOverS2_real f_kode
    rw [Real.sq_sqrt hd0]
  rw [hd_eq hd1.1, hd_eq hd2.1]
  have ht1_0 : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg d1
  have ht2_0 : 0 ≤ Real.sqrt d2 := Real.sqrt_nonneg d2
  have ht1_1 : Real.sqrt d1 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd1.1; nlinarith [hd1.2]
  have ht2_1 : Real.sqrt d2 ≤ 1 / 4 := by
    have := Real.sq_sqrt hd2.1; nlinarith [hd2.2]
  have hf_lt : f_kode (Real.sqrt d2) < f_kode (Real.sqrt d1) :=
    kode_aux_props.2.1 ⟨ht1_0, ht1_1⟩ ⟨ht2_0, ht2_1⟩ (Real.sqrt_lt_sqrt hd1.1 hlt)
  have hf2_pos : 0 < f_kode (Real.sqrt d2) := kode_aux_props.1 _ ⟨ht2_0, ht2_1⟩
  have hden_pos : 0 < 4 * (f_kode (Real.sqrt d2)) ^ 2 := by positivity
  have hden_lt : 4 * (f_kode (Real.sqrt d2)) ^ 2 < 4 * (f_kode (Real.sqrt d1)) ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

/-! ## Soundness of Concave/Monotone Kernel Enclosures & Corner Dictionaries -/

private theorem ok_of_add_left {a b : B} (h : (B.add a b).ok = true) : a.ok = true :=
  (band_eq_true_iff.mp h).1

private theorem ok_of_add_right {a b : B} (h : (B.add a b).ok = true) : b.ok = true :=
  (band_eq_true_iff.mp h).2

private theorem ok_of_mul_left {a b : B} (h : (B.mul a b).ok = true) : a.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact (band_eq_true_iff.mp h).1
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h; exact (band_eq_true_iff.mp h).1
    · rw [hz, bsel_true] at h; exact (band_eq_true_iff.mp h).1

private theorem ok_of_mul_right {a b : B} (h : (B.mul a b).ok = true) : b.ok = true := by
  unfold B.mul at h; dsimp only at h
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at h; exact (band_eq_true_iff.mp h).2
  · rw [hnn, bsel_true] at h
    unfold B.mulNonnegR at h; dsimp only at h
    cases hz : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hz, bsel_false] at h; exact (band_eq_true_iff.mp h).2
    · rw [hz, bsel_true] at h; exact (band_eq_true_iff.mp h).2

theorem Bmem_GDerivPt {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Bmem (GDerivPt pB) (G_deriv1 p) := by
  unfold GDerivPt
  have hfourL : Bmem fourL (4 * cL_real) := Bmem_mul Bmem_four Bmem_cL
  by_cases heq : B.exactEq pB B.zero = true
  · rw [if_pos heq]
    have hp_zero : p = 0 := B.exactEq_sound heq hp Bmem_zero
    subst hp_zero
    unfold G_deriv1; rw [if_pos rfl]
    exact hfourL
  · rw [if_neg heq]
    by_cases hle : B.le pB (B.ofRat 1 16) = true
    · rw [if_pos hle]
      have hp_le : p ≤ (1 : ℝ) / 16 :=
        B.le_sound hle hp (by simpa using Bmem_ofRat 1 16)
      set t := Real.sqrt p
      have ht0 : 0 ≤ t := Real.sqrt_nonneg p
      have htsq : t ^ 2 = p := Real.sq_sqrt hp0
      have ht1 : t ≤ 1 / 4 := by nlinarith
      have htB : Bmem (B.sqrtNonneg pB) t := Bmem_sqrtNonneg hp
      obtain ⟨hpj0, hpj1, _⟩ := psiJet_sound htB ht0 (by linarith)
      have hval_eq : G_deriv1 p =
          4 * cL_real - (t * (3 * psi_kern t + t * deriv psi_kern t)) / 2 := by
        unfold G_deriv1
        rcases hp0.eq_or_lt with rfl | hp_pos
        · rw [if_pos rfl]; simp [t]
        · rw [if_neg hp_pos.ne']
          have ht_pos : 0 < t := Real.sqrt_pos.mpr hp_pos
          have hd := (G_deriv_corner_zero ht_pos (by linarith)).1
          rw [htsq] at hd; rw [hd]; unfold phi1_kern; ring
      rw [hval_eq]
      exact Bmem_sub hfourL
        (Bmem_div
          (Bmem_mul htB (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul htB hpj1)))
          Bmem_two)
    · rw [if_neg hle]
      rcases hp0.eq_or_lt with rfl | hp_pos
      · intro hok
        unfold GJet GTaylor2 Jet2.mul Jet2.scale Jet2.addConst Jet2.add Jet2.sqrt Jet2.var at hok
        dsimp only at hok
        have h1 := ok_of_mul_left (ok_of_add_left hok)
        have h2 := ok_of_add_left (ok_of_add_right (ok_of_mul_right h1))
        unfold B.sqrt B.sqrtR B.sqrtNonnegR B.fromNonnegBounds at h2
        dsimp only at h2
        obtain ⟨hpB_ok, hsqrtV⟩ := band_eq_true_iff.mp h2
        exact absurd (pos_of_sqrtV hsqrtV (hp hpB_ok)) (lt_irrefl 0)
      · unfold G_deriv1 GJet
        rw [if_neg hp_pos.ne']
        exact (GTaylor2_sound hp hp_pos hp1).mem1

theorem Bmem_GDerivSafe {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi < 1) (hp : pLo ≤ p ∧ p ≤ pHi) :
    Bmem (GDerivSafe pLoB pHiB) (G_deriv1 p) := by
  unfold GDerivSafe
  have hdHi := Bmem_GDerivPt hhi (by linarith [hp.1, hp.2]) h1
  have hdLo := Bmem_GDerivPt hlo h0 (by linarith [hp.1, hp.2])
  have hanti := G_deriv1_strictAntiOn.antitoneOn
  have hle1 : G_deriv1 pHi ≤ G_deriv1 p :=
    hanti ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by linarith [hp.1, hp.2], h1⟩ hp.2
  have hle2 : G_deriv1 p ≤ G_deriv1 pLo :=
    hanti ⟨h0, by linarith [hp.1, hp.2]⟩ ⟨by linarith [hp.1], by linarith [hp.2]⟩ hp.1
  exact Bmem_hull hdHi hdLo
    ⟨le_trans (min_le_left _ _) hle1, le_trans hle2 (le_max_right _ _)⟩

private theorem G_kern_le_tangent {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G_kern p ≤ G_kern q + G_deriv1 q * (p - q) := by
  have hdiff_Ioo : DifferentiableOn ℝ G_kern (Set.Ioo 0 1) := fun z hz =>
    (GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h)
      hz.1 hz.2).deriv1.self_of_nhds.differentiableAt.differentiableWithinAt
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have hcont : ContinuousOn G_kern (Set.Icc p q) :=
      G_kern_continuousOn.mono (fun z hz => ⟨le_trans hp0 hz.1, le_trans hz.2 hq1.le⟩)
    have hdiff : DifferentiableOn ℝ G_kern (Set.Ioo p q) :=
      hdiff_Ioo.mono (fun z hz => ⟨lt_of_le_of_lt hp0 hz.1, lt_trans hz.2 hq1⟩)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope G_kern hlt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hp0 hc.1
    have hd_gt : G_deriv1 q < deriv G_kern c := by
      have := G_deriv1_strictAntiOn ⟨hc_pos.le, lt_trans hc.2 hq1⟩ ⟨hq0, hq1⟩ hc.2
      unfold G_deriv1 at this
      rwa [if_neg hc_pos.ne'] at this
    have hqp_pos : 0 < q - p := sub_pos.mpr hlt
    have hdiff_eq : G_kern q - G_kern p = deriv G_kern c * (q - p) := by
      rw [hslope, div_mul_cancel₀ _ hqp_pos.ne']
    nlinarith
  · simp
  · have hcont : ContinuousOn G_kern (Set.Icc q p) :=
      G_kern_continuousOn.mono (fun z hz => ⟨le_trans hq0 hz.1, le_trans hz.2 hp1⟩)
    have hdiff : DifferentiableOn ℝ G_kern (Set.Ioo q p) :=
      hdiff_Ioo.mono (fun z hz => ⟨lt_of_le_of_lt hq0 hz.1, lt_of_lt_of_le hz.2 hp1⟩)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope G_kern hgt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt hq0 hc.1
    have hd_lt : deriv G_kern c < G_deriv1 q := by
      have := G_deriv1_strictAntiOn ⟨hq0, hq1⟩ ⟨hc_pos.le, lt_of_lt_of_le hc.2 hp1⟩ hc.1
      unfold G_deriv1 at this
      rwa [if_neg hc_pos.ne'] at this
    have hpq_pos : 0 < p - q := sub_pos.mpr hgt
    have hdiff_eq : G_kern p - G_kern q = deriv G_kern c * (p - q) := by
      rw [hslope, div_mul_cancel₀ _ hpq_pos.ne']
    nlinarith

private theorem G_kern_min_le {pLo pHi p : ℝ} (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1)
    (hp : pLo ≤ p ∧ p ≤ pHi) :
    min (G_kern pLo) (G_kern pHi) ≤ G_kern p := by
  have hpLo_le_pHi : pLo ≤ pHi := le_trans hp.1 hp.2
  rcases hpLo_le_pHi.eq_or_lt with rfl | hlt
  · have : p = pLo := le_antisymm hp.2 hp.1
    subst this; exact min_le_left _ _
  · set θ := (p - pLo) / (pHi - pLo)
    have hden_pos : 0 < pHi - pLo := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp.1) hden_pos.le
    have h1mθ0 : 0 ≤ 1 - θ := by
      have : 1 - θ = (pHi - p) / (pHi - pLo) := by
        dsimp [θ]; field_simp [hden_pos.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hp.2) hden_pos.le
    have hcomb : (1 - θ) * pLo + θ * pHi = p := by
      dsimp [θ]; field_simp [hden_pos.ne']; ring
    have hconc := G_kern_strictConcaveOn.concaveOn.2
      ⟨h0, le_trans hpLo_le_pHi h1⟩ ⟨le_trans h0 hpLo_le_pHi, h1⟩
      h1mθ0 hθ0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hm1 : min (G_kern pLo) (G_kern pHi) ≤ G_kern pLo := min_le_left _ _
    have hm2 : min (G_kern pLo) (G_kern pHi) ≤ G_kern pHi := min_le_right _ _
    nlinarith

theorem Bmem_GValEncl {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi) :
    Bmem (GValEncl pLoB pHiB) (G_kern p) := by
  unfold GValEncl
  by_cases hboth1 : band (B.exactEq pLoB B.one) (B.exactEq pHiB B.one) = true
  · rw [if_pos hboth1]
    obtain ⟨he1, he2⟩ := band_eq_true_iff.mp hboth1
    have hpLo1 : pLo = 1 := B.exactEq_sound he1 hlo Bmem_one
    have hpHi1 : pHi = 1 := B.exactEq_sound he2 hhi Bmem_one
    have hp_eq1 : p = 1 := by linarith [hp.1, hp.2]
    rw [hp_eq1, G_kern_one]
    exact Bmem_zero
  · rw [if_neg hboth1]
    by_cases hlt1 : B.lt pLoB B.one = true
    · rw [if_pos hlt1]
      have hpLo_lt1 : pLo < 1 := B.lt_sound hlt1 hlo Bmem_one
      have hp0 : 0 ≤ p := le_trans h0 hp.1
      have hp1 : p ≤ 1 := le_trans hp.2 h1
      have hpHi0 : 0 ≤ pHi := le_trans hp0 hp.2
      have hga : Bmem (GArb pLoB) (G_kern pLo) := Bmem_GArb hlo h0 hpLo_lt1.le
      have hgb : Bmem (GArb pHiB) (G_kern pHi) := Bmem_GArb hhi hpHi0 h1
      have hglo : Bmem (B.min (GArb pLoB) (GArb pHiB)) (min (G_kern pLo) (G_kern pHi)) :=
        Bmem_min hga hgb
      have hmin_le : min (G_kern pLo) (G_kern pHi) ≤ G_kern p := G_kern_min_le h0 h1 hp
      have hgpLo : Bmem (GDerivPt pLoB) (G_deriv1 pLo) := Bmem_GDerivPt hlo h0 hpLo_lt1
      have htanLo : G_kern p ≤ G_kern pLo + G_deriv1 pLo * (p - pLo) :=
        G_kern_le_tangent h0 hpLo_lt1 hp0 hp1
      have hgiv : Bmem (GArb (B.hull pLoB pHiB)) (G_kern p) :=
        Bmem_GArb
          (Bmem_hull hlo hhi ⟨le_trans (min_le_left _ _) hp.1, le_trans hp.2 (le_max_right _ _)⟩)
          hp0 hp1
      have hfallback :
          ∃ hi_val : ℝ,
            Bmem (B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB)))
              hi_val ∧ G_kern p ≤ hi_val := by
        refine ⟨G_kern pLo + max 0 (G_deriv1 pLo) * (pHi - pLo),
          Bmem_add hga (Bmem_mul (Bmem_max Bmem_zero hgpLo) (Bmem_sub hhi hlo)), ?_⟩
        have hm0 : 0 ≤ max (0 : ℝ) (G_deriv1 pLo) := le_max_left _ _
        have hm1 : G_deriv1 pLo ≤ max (0 : ℝ) (G_deriv1 pLo) := le_max_right _ _
        nlinarith [hp.1, hp.2]
      suffices hghi : ∃ hi_val : ℝ,
          Bmem (if B.nonpos (GDerivPt pLoB) then GArb pLoB
            else if B.lt pHiB B.one then
              let gpHi := GDerivPt pHiB
              if B.nonneg gpHi then GArb pHiB
              else if band (B.pos (GDerivPt pLoB)) (B.negPred gpHi) then
                let num := B.add (B.sub (B.mul (GDerivPt pLoB) (GArb pHiB))
                                        (B.mul gpHi (GArb pLoB)))
                              (B.mul (B.mul (GDerivPt pLoB) (B.neg gpHi)) (B.sub pHiB pLoB))
                B.div num (B.sub (GDerivPt pLoB) gpHi)
              else
                B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB))
            else
              B.add (GArb pLoB) (B.mul (B.max B.zero (GDerivPt pLoB)) (B.sub pHiB pLoB)))
            hi_val ∧ G_kern p ≤ hi_val by
        obtain ⟨hi_val, hhi_mem, hle_hi⟩ := hghi
        refine Bmem_interOpt ?_ hgiv
        exact Bmem_hull hglo hhi_mem
          ⟨le_trans (min_le_left _ _) hmin_le, le_trans hle_hi (le_max_right _ _)⟩
      by_cases hnpLo : B.nonpos (GDerivPt pLoB) = true
      · rw [if_pos hnpLo]
        have hdLo_np : G_deriv1 pLo ≤ 0 := B.nonpos_sound hnpLo hgpLo
        exact ⟨G_kern pLo, hga, by nlinarith [hp.1]⟩
      · rw [if_neg hnpLo]
        by_cases hltHi : B.lt pHiB B.one = true
        · rw [if_pos hltHi]
          have hpHi_lt1 : pHi < 1 := B.lt_sound hltHi hhi Bmem_one
          have hgpHi : Bmem (GDerivPt pHiB) (G_deriv1 pHi) := Bmem_GDerivPt hhi hpHi0 hpHi_lt1
          have htanHi : G_kern p ≤ G_kern pHi + G_deriv1 pHi * (p - pHi) :=
            G_kern_le_tangent hpHi0 hpHi_lt1 hp0 hp1
          dsimp only
          by_cases hnnHi : B.nonneg (GDerivPt pHiB) = true
          · rw [if_pos hnnHi]
            have hdHi_nn : 0 ≤ G_deriv1 pHi := B.nonneg_sound hnnHi hgpHi
            exact ⟨G_kern pHi, hgb, by nlinarith [hp.2]⟩
          · rw [if_neg hnnHi]
            by_cases hsec : band (B.pos (GDerivPt pLoB)) (B.negPred (GDerivPt pHiB)) = true
            · rw [if_pos hsec]
              obtain ⟨hposLo, hnegHi⟩ := band_eq_true_iff.mp hsec
              have hdLo_pos : 0 < G_deriv1 pLo := B.pos_sound hposLo hgpLo
              have hdHi_neg : G_deriv1 pHi < 0 := B.negPred_sound hnegHi hgpHi
              set dLo := G_deriv1 pLo
              set dHi := G_deriv1 pHi
              have hnum_mem := Bmem_add
                (Bmem_sub (Bmem_mul hgpLo hgb) (Bmem_mul hgpHi hga))
                (Bmem_mul (Bmem_mul hgpLo (Bmem_neg hgpHi)) (Bmem_sub hhi hlo))
              have hdiv_mem := Bmem_div hnum_mem (Bmem_sub hgpLo hgpHi)
              refine ⟨((dLo * G_kern pHi - dHi * G_kern pLo) +
                  (dLo * (-dHi)) * (pHi - pLo)) / (dLo - dHi), hdiv_mem, ?_⟩
              have hden_pos : 0 < dLo - dHi := by linarith
              rw [le_div_iff₀ hden_pos]
              have hcomb_le :
                  G_kern p * (dLo - dHi) ≤
                    (-dHi) * (G_kern pLo + dLo * (p - pLo)) +
                      dLo * (G_kern pHi + dHi * (p - pHi)) := by
                nlinarith [htanLo, htanHi]
              linarith
            · rw [if_neg hsec]
              exact hfallback
        · rw [if_neg hltHi]
          exact hfallback
    · rw [if_neg hlt1]
      exact fun h => Bool.noConfusion h

theorem Bmem_shEnclNonneg {p0LoB p0HiB p1LoB p1HiB : B} {p0Lo p0Hi p1Lo p1Hi p0 p1 : ℝ}
    (hp0l : Bmem p0LoB p0Lo) (hp0h : Bmem p0HiB p0Hi)
    (hp1l : Bmem p1LoB p1Lo) (hp1h : Bmem p1HiB p1Hi)
    (hdom : 0 ≤ p0Lo ∧ p0Hi ≤ 1 ∧ 0 ≤ p1Lo ∧ p1Hi ≤ 1)
    (hp0 : p0Lo ≤ p0 ∧ p0 ≤ p0Hi) (hp1 : p1Lo ≤ p1 ∧ p1 ≤ p1Hi) :
    Bmem (shEnclNonneg p0LoB p0HiB p1LoB p1HiB) (sh_twoPt p0 p1) := by
  unfold shEnclNonneg sh_twoPt
  have hfSh_mem : ∀ {qB : B} {q : ℝ}, Bmem qB q → 0 ≤ q → q ≤ 1 →
      Bmem (fSh qB) (fSh_real q) := fun hq hq0 hq1 =>
    Bmem_sub hq (Bmem_div (Bmem_GArb hq hq0 hq1) (Bmem_mul Bmem_four Bmem_cL))
  obtain ⟨hd0l, hd0h, hd1l, hd1h⟩ := hdom
  have hm0l := hfSh_mem hp0l hd0l (by linarith [hp0.1, hp0.2])
  have hm0h := hfSh_mem hp0h (by linarith [hp0.1, hp0.2]) hd0h
  have hm1l := hfSh_mem hp1l hd1l (by linarith [hp1.1, hp1.2])
  have hm1h := hfSh_mem hp1h (by linarith [hp1.1, hp1.2]) hd1h
  have hmono := fSh_real_strictMonoOn.monotoneOn
  have hf1_lo : fSh_real p1Lo ≤ fSh_real p1 :=
    hmono ⟨hd1l, by linarith [hp1.1, hp1.2]⟩ ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ hp1.1
  have hf1_hi : fSh_real p1 ≤ fSh_real p1Hi :=
    hmono ⟨by linarith [hp1.1], by linarith [hp1.2]⟩ ⟨by linarith [hp1.1, hp1.2], hd1h⟩ hp1.2
  have hf0_lo : fSh_real p0Lo ≤ fSh_real p0 :=
    hmono ⟨hd0l, by linarith [hp0.1, hp0.2]⟩ ⟨by linarith [hp0.1], by linarith [hp0.2]⟩ hp0.1
  have hf0_hi : fSh_real p0 ≤ fSh_real p0Hi :=
    hmono ⟨by linarith [hp0.1], by linarith [hp0.2]⟩ ⟨by linarith [hp0.1, hp0.2], hd0h⟩ hp0.2
  exact Bmem_hull (Bmem_sub hm1l hm0h) (Bmem_sub hm1h hm0l)
    ⟨le_trans (min_le_left _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

/-- Certified outer bounds on `[0, tMax]` returned by `precomputeCornerConsts`. -/
structure CornerConstsSound (cc : CornerConsts) (tMax : ℝ) : Prop where
  w0Lo_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.w0Lo v ∧ v ≤ w0_kern t
  w0Hi_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.w0Hi v ∧ w0_kern t ≤ v
  phi1Hi_bound : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.phi1Hi v ∧ phi1_kern t ≤ v
  psiHi_bound  : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.psiHi v ∧ psi_kern t ≤ v
  cgHi_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.cgHi v ∧ cg_kern t ≤ v
  cqLo_bound   : ∀ t ∈ Set.Icc 0 tMax, ∃ v, Bmem cc.cqLo v ∧ v ≤ cq_kern t

private structure CornerAccValid (S : Set ℝ) (cc : CornerConsts) : Prop where
  inh_w0Lo : ∃ v, Bmem cc.w0Lo v
  inh_w0Hi : ∃ v, Bmem cc.w0Hi v
  inh_phi1 : ∃ v, Bmem cc.phi1Hi v
  inh_psi  : ∃ v, Bmem cc.psiHi v
  inh_cg   : ∃ v, Bmem cc.cgHi v
  inh_cq   : ∃ v, Bmem cc.cqLo v
  w0Lo_b   : ∀ t ∈ S, ∃ v, Bmem cc.w0Lo v ∧ v ≤ w0_kern t
  w0Hi_b   : ∀ t ∈ S, ∃ v, Bmem cc.w0Hi v ∧ w0_kern t ≤ v
  phi1Hi_b : ∀ t ∈ S, ∃ v, Bmem cc.phi1Hi v ∧ phi1_kern t ≤ v
  psiHi_b  : ∀ t ∈ S, ∃ v, Bmem cc.psiHi v ∧ psi_kern t ≤ v
  cgHi_b   : ∀ t ∈ S, ∃ v, Bmem cc.cgHi v ∧ cg_kern t ≤ v
  cqLo_b   : ∀ t ∈ S, ∃ v, Bmem cc.cqLo v ∧ v ≤ cq_kern t

private theorem brecOn_succ_apply {α : Type} (k : Nat)
    (F : (t : Nat) → Nat.below (motive := fun _ => α → α) t → α → α) (acc : α) :
    Nat.brecOn (motive := fun _ => α → α) (k + 1) F acc =
      F k.succ (Nat.brecOn.go k F) acc := rfl

private theorem loop_def (tMax : B) (nSub m : Nat) (acc : CornerConsts) :
    precomputeCornerLoop tMax nSub m acc =
      Nat.brecOn (motive := fun _ => CornerConsts → CornerConsts) m
        (precomputeCornerLoop._f tMax nSub) acc := by
  delta precomputeCornerLoop; rfl

private theorem loop_go_fst (tMax : B) (nSub k : Nat) (acc : CornerConsts) :
    (Nat.brecOn.go (motive := fun _ => CornerConsts → CornerConsts) k
      (precomputeCornerLoop._f tMax nSub)).1 acc =
      precomputeCornerLoop tMax nSub k acc := by
  delta precomputeCornerLoop; rfl

private theorem precomputeCornerLoop_zero (tMax : B) (nSub : Nat) (acc : CornerConsts) :
    precomputeCornerLoop tMax nSub 0 acc = acc := by
  rw [loop_def]; rfl

private theorem precomputeCornerLoop_succ_of_eq (tMax : B) (nSub k : Nat) (acc : CornerConsts)
    (pj0 pj1 pj2 : B)
    (hpj : psiJet (B.hull
      (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) (B.ofInt (Int.ofNat nSub)))
      (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) (B.ofInt (Int.ofNat nSub)))) =
        (pj0, pj1, pj2)) :
    precomputeCornerLoop tMax nSub (k + 1) acc =
      (let bN := B.ofInt (Int.ofNat nSub)
       let tk := B.hull
         (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
         (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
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
           cqLo   := B.min acc.cqLo cq }) := by
  rw [loop_def, brecOn_succ_apply]
  change (let bN := B.ofInt (Int.ofNat nSub)
          let tk := B.hull
            (B.div (B.mul tMax (B.ofInt (Int.ofNat k))) bN)
            (B.div (B.mul tMax (B.ofInt (Int.ofNat (k + 1)))) bN)
          let (pj0', pj1', pj2') := psiJet tk
          let w0 := B.div (B.add (B.add (B.mul B.three pj0') (B.mul (B.mul B.five tk) pj1'))
                            (B.mul (B.sq tk) pj2')) B.four
          let phi1 := B.div (B.add (B.mul B.three pj0') (B.mul tk pj1')) B.two
          let sq := B.sqrt (B.sub B.one (B.sq tk))
          let cg := B.sub (B.add cL (B.div B.one (B.add B.one sq))) (B.div (B.mul tk pj0') B.four)
          let cq := B.sub (B.div B.one sq) (B.div (B.mul tk phi1) B.two)
          (Nat.brecOn.go (motive := fun _ => CornerConsts → CornerConsts) k
            (precomputeCornerLoop._f tMax nSub)).1
            { w0Lo   := B.min acc.w0Lo w0
              w0Hi   := B.max acc.w0Hi w0
              phi1Hi := B.max acc.phi1Hi phi1
              psiHi  := B.max acc.psiHi pj0'
              cgHi   := B.max acc.cgHi cg
              cqLo   := B.min acc.cqLo cq }) = _
  dsimp only
  rw [hpj]
  dsimp only
  rw [loop_go_fst]

private theorem precomputeCornerLoop_sound {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub) :
    ∀ (m : Nat), m ≤ nSub → ∀ (S : Set ℝ) (acc : CornerConsts),
      CornerAccValid S acc →
      CornerAccValid
        (S ∪ {t | ∃ k < m, tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧
                            t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)})
        (precomputeCornerLoop tMaxB nSub m acc) := by
  intro m
  induction m with
  | zero =>
    intro _ S acc hacc
    rw [precomputeCornerLoop_zero]
    have hempty : {t : ℝ | ∃ k < (0 : Nat), tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧
        t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)} = ∅ := by
      ext t; simp
    rw [hempty, Set.union_empty]
    exact hacc
  | succ k ih =>
    intro hk_le S acc hacc
    have hnR : (0 : ℝ) < (nSub : ℝ) := Nat.cast_pos.mpr hn
    let bN := B.ofInt (Int.ofNat nSub)
    have hbN : Bmem bN (nSub : ℝ) := by simpa [bN] using Bmem_ofInt (Int.ofNat nSub)
    let tk := B.hull
      (B.div (B.mul tMaxB (B.ofInt (Int.ofNat k))) bN)
      (B.div (B.mul tMaxB (B.ofInt (Int.ofNat (k + 1)))) bN)
    rcases hpj_eq : psiJet tk with ⟨pj0, pj1, pj2⟩
    let w0B := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five tk) pj1))
                      (B.mul (B.sq tk) pj2)) B.four
    let phi1B := B.div (B.add (B.mul B.three pj0) (B.mul tk pj1)) B.two
    let sqB := B.sqrt (B.sub B.one (B.sq tk))
    let cgB := B.sub (B.add cL (B.div B.one (B.add B.one sqB))) (B.div (B.mul tk pj0) B.four)
    let cqB := B.sub (B.div B.one sqB) (B.div (B.mul tk phi1B) B.two)
    have hloop_eq : precomputeCornerLoop tMaxB nSub (k + 1) acc =
        precomputeCornerLoop tMaxB nSub k
          { w0Lo   := B.min acc.w0Lo w0B
            w0Hi   := B.max acc.w0Hi w0B
            phi1Hi := B.max acc.phi1Hi phi1B
            psiHi  := B.max acc.psiHi pj0
            cgHi   := B.max acc.cgHi cgB
            cqLo   := B.min acc.cqLo cqB } :=
      precomputeCornerLoop_succ_of_eq tMaxB nSub k acc pj0 pj1 pj2 hpj_eq
    rw [hloop_eq]
    set Ik : Set ℝ :=
      {t | tMax * (k : ℝ) / (nSub : ℝ) ≤ t ∧ t ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)}
    have hstep_mem : ∀ t ∈ Ik,
        Bmem w0B (w0_kern t) ∧ Bmem phi1B (phi1_kern t) ∧ Bmem pj0 (psi_kern t) ∧
        Bmem cgB (cg_kern t) ∧ Bmem cqB (cq_kern t) := by
      intro t ⟨ht_lo, ht_hi⟩
      have hloB : Bmem (B.div (B.mul tMaxB (B.ofInt (Int.ofNat k))) bN)
          (tMax * (k : ℝ) / (nSub : ℝ)) :=
        Bmem_div (Bmem_mul ht (by simpa using Bmem_ofInt (Int.ofNat k))) hbN
      have hhiB : Bmem (B.div (B.mul tMaxB (B.ofInt (Int.ofNat (k + 1)))) bN)
          (tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)) :=
        Bmem_div (Bmem_mul ht (by simpa using Bmem_ofInt (Int.ofNat (k + 1)))) hbN
      have htk : Bmem tk t :=
        Bmem_hull hloB hhiB ⟨le_trans (min_le_left _ _) ht_lo, le_trans ht_hi (le_max_right _ _)⟩
      have ht_nn : 0 ≤ t := le_trans (by positivity) ht_lo
      have ht_le_tMax : t ≤ tMax := by
        have hk1_le : ((k + 1 : Nat) : ℝ) ≤ (nSub : ℝ) := Nat.cast_le.mpr hk_le
        have hdiv_le : ((k + 1 : Nat) : ℝ) / (nSub : ℝ) ≤ 1 := (div_le_one hnR).mpr hk1_le
        have : tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ) =
            tMax * (((k + 1 : Nat) : ℝ) / (nSub : ℝ)) := by ring
        nlinarith
      have hpj_raw := psiJet_sound htk ht_nn (le_trans ht_le_tMax ht1)
      rw [hpj_eq] at hpj_raw
      obtain ⟨hpj0, hpj1, hpj2⟩ := hpj_raw
      have hw0 : Bmem w0B (w0_kern t) := by
        unfold w0_kern
        exact Bmem_div
          (Bmem_add
            (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul (Bmem_mul Bmem_five htk) hpj1))
            (Bmem_mul (Bmem_sq htk) hpj2))
          Bmem_four
      have hphi1 : Bmem phi1B (phi1_kern t) := by
        unfold phi1_kern
        exact Bmem_div (Bmem_add (Bmem_mul Bmem_three hpj0) (Bmem_mul htk hpj1)) Bmem_two
      have hsq : Bmem sqB (Real.sqrt (1 - t ^ 2)) :=
        Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq htk))
      have hcg : Bmem cgB (cg_kern t) := by
        unfold cg_kern
        exact Bmem_sub
          (Bmem_add Bmem_cL (Bmem_div Bmem_one (Bmem_add Bmem_one hsq)))
          (Bmem_div (Bmem_mul htk hpj0) Bmem_four)
      have hcq : Bmem cqB (cq_kern t) := by
        unfold cq_kern
        exact Bmem_sub (Bmem_div Bmem_one hsq) (Bmem_div (Bmem_mul htk hphi1) Bmem_two)
      exact ⟨hw0, hphi1, hpj0, hcg, hcq⟩
    set ts := tMax * (k : ℝ) / (nSub : ℝ)
    have hts_mem : ts ∈ Ik := by
      refine ⟨le_rfl, ?_⟩
      dsimp [ts]
      have hk_lt : (k : ℝ) ≤ ((k + 1 : Nat) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_lt ht0.le) hnR.le
    obtain ⟨hw0_s, hphi1_s, hpj0_s, hcg_s, hcq_s⟩ := hstep_mem ts hts_mem
    obtain ⟨v_w0l, hv_w0l⟩ := hacc.inh_w0Lo
    obtain ⟨v_w0h, hv_w0h⟩ := hacc.inh_w0Hi
    obtain ⟨v_phi, hv_phi⟩ := hacc.inh_phi1
    obtain ⟨v_psi, hv_psi⟩ := hacc.inh_psi
    obtain ⟨v_cg,  hv_cg⟩  := hacc.inh_cg
    obtain ⟨v_cq,  hv_cq⟩  := hacc.inh_cq
    have hacc' : CornerAccValid (S ∪ Ik)
        { w0Lo   := B.min acc.w0Lo w0B
          w0Hi   := B.max acc.w0Hi w0B
          phi1Hi := B.max acc.phi1Hi phi1B
          psiHi  := B.max acc.psiHi pj0
          cgHi   := B.max acc.cgHi cgB
          cqLo   := B.min acc.cqLo cqB } := by
      refine ⟨
        ⟨_, Bmem_min hv_w0l hw0_s⟩,
        ⟨_, Bmem_max hv_w0h hw0_s⟩,
        ⟨_, Bmem_max hv_phi hphi1_s⟩,
        ⟨_, Bmem_max hv_psi hpj0_s⟩,
        ⟨_, Bmem_max hv_cg hcg_s⟩,
        ⟨_, Bmem_min hv_cq hcq_s⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hle⟩ := hacc.w0Lo_b t htS
          exact ⟨_, Bmem_min hv hw0_s, le_trans (min_le_left _ _) hle⟩
        · exact ⟨_, Bmem_min hv_w0l (hstep_mem t htI).1, min_le_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.w0Hi_b t htS
          exact ⟨_, Bmem_max hv hw0_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_w0h (hstep_mem t htI).1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.phi1Hi_b t htS
          exact ⟨_, Bmem_max hv hphi1_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_phi (hstep_mem t htI).2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.psiHi_b t htS
          exact ⟨_, Bmem_max hv hpj0_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_psi (hstep_mem t htI).2.2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hge⟩ := hacc.cgHi_b t htS
          exact ⟨_, Bmem_max hv hcg_s, le_trans hge (le_max_left _ _)⟩
        · exact ⟨_, Bmem_max hv_cg (hstep_mem t htI).2.2.2.1, le_max_right _ _⟩
      · intro t htU; rcases htU with htS | htI
        · obtain ⟨v, hv, hle⟩ := hacc.cqLo_b t htS
          exact ⟨_, Bmem_min hv hcq_s, le_trans (min_le_left _ _) hle⟩
        · exact ⟨_, Bmem_min hv_cq (hstep_mem t htI).2.2.2.2, min_le_right _ _⟩
    have hset_eq :
        (S ∪ Ik) ∪ {t | ∃ j < k, tMax * (j : ℝ) / (nSub : ℝ) ≤ t ∧
                                  t ≤ tMax * ((j + 1 : Nat) : ℝ) / (nSub : ℝ)} =
        S ∪ {t | ∃ j < k + 1, tMax * (j : ℝ) / (nSub : ℝ) ≤ t ∧
                               t ≤ tMax * ((j + 1 : Nat) : ℝ) / (nSub : ℝ)} := by
      ext t
      simp only [Set.mem_union]
      constructor
      · rintro ((htS | htIk) | ⟨j, hj, h1, h2⟩)
        · exact Or.inl htS
        · exact Or.inr ⟨k, Nat.lt_succ_self k, htIk.1, htIk.2⟩
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · rintro (htS | ⟨j, hj, h1, h2⟩)
        · exact Or.inl (Or.inl htS)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, h1, h2⟩
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
    rw [← hset_eq]
    exact ih (Nat.le_of_succ_le hk_le) (S ∪ Ik) _ hacc'

theorem precomputeCornerConsts_sound {tMaxB : B} {tMax : ℝ} {nSub : Nat}
    (ht : Bmem tMaxB tMax) (ht0 : 0 < tMax) (ht1 : tMax ≤ 3 / 4) (hn : 0 < nSub) :
    CornerConstsSound (precomputeCornerConsts tMaxB nSub) tMax := by
  unfold precomputeCornerConsts
  have hinit : CornerAccValid ∅
      { w0Lo   := B.ofInt 100
        w0Hi   := B.ofInt (-100)
        phi1Hi := B.zero
        psiHi  := B.ofInt (-100)
        cgHi   := B.zero
        cqLo   := B.ofInt 100 } :=
    ⟨⟨_, Bmem_ofInt 100⟩, ⟨_, Bmem_ofInt (-100)⟩, ⟨_, Bmem_zero⟩,
     ⟨_, Bmem_ofInt (-100)⟩, ⟨_, Bmem_zero⟩, ⟨_, Bmem_ofInt 100⟩,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h,
     fun _ h => False.elim h⟩
  have hres := precomputeCornerLoop_sound ht ht0 ht1 hn nSub le_rfl ∅ _ hinit
  have hcover : ∀ t ∈ Set.Icc 0 tMax,
      t ∈ (∅ : Set ℝ) ∪ {u | ∃ k < nSub, tMax * (k : ℝ) / (nSub : ℝ) ≤ u ∧
                                          u ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ)} := by
    intro t ht_mem
    right
    have hnR : (0 : ℝ) < (nSub : ℝ) := Nat.cast_pos.mpr hn
    refine nat_grid_cover
      (fun u => ∃ k < nSub, tMax * (k : ℝ) / (nSub : ℝ) ≤ u ∧
                             u ≤ tMax * ((k + 1 : Nat) : ℝ) / (nSub : ℝ))
      (fun k => tMax * (k : ℝ) / (nSub : ℝ)) hn
      (fun k hk u hu0 hu1 => ⟨k, hk, hu0, hu1⟩) ?_ ?_
    · simp [ht_mem.1]
    · rw [mul_div_cancel_right₀ tMax hnR.ne']
      exact ht_mem.2
  exact ⟨
    fun t ht_m => hres.w0Lo_b t (hcover t ht_m),
    fun t ht_m => hres.w0Hi_b t (hcover t ht_m),
    fun t ht_m => hres.phi1Hi_b t (hcover t ht_m),
    fun t ht_m => hres.psiHi_b t (hcover t ht_m),
    fun t ht_m => hres.cgHi_b t (hcover t ht_m),
    fun t ht_m => hres.cqLo_b t (hcover t ht_m)⟩

end YuHalf.Kernel

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Active coordinates, sections, and choice of a splitting coordinate ((M) Section 9.3, Lemma 9.4)

Properties of active coordinates (`IsActive`, `activeSet`) and coordinate sections (`secPlus`, `secMinus`),
together with (M) Lemma 9.4 (l. 2293-2310): every increasing Boolean function `f` of mean `m = E f` with at
least four active coordinates has an active coordinate `i` whose first-level Fourier coefficient `x = f̂({i})`
satisfies `0 < x ≤ b(m)`, and the sections `f₋, f₊` in coordinate `i` have means `m - x` and `m + x` and strictly
fewer active coordinates than `f`.

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2284-2310, 2441-2451, 2504.
-/

namespace QStab.Sec9

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Cap `b(m)` and domain `Ω` ((M) (9.8), l. 2290-2310) -/

/-- `b(m) ≤ 1 - |m|` for all `m` ((M) l. 2310). -/
theorem bcap_le_one_sub_abs (m : ℝ) : bcap m ≤ 1 - |m| :=
  min_le_right _ _

/-- If `|m| ≤ 1` and `0 ≤ x ≤ b(m)`, then `(m, x) ∈ Ω` and `m ± x ∈ [-1, 1]` ((M) l. 2310, 2347). -/
theorem inOmega_of_le_bcap {m x : ℝ} (hm : |m| ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ bcap m) :
    InOmega m x ∧ |m + x| ≤ 1 ∧ |m - x| ≤ 1 := by
  obtain ⟨hml, hmr⟩ := abs_le.mp hm
  have hb : x ≤ 1 - |m| := hx1.trans (bcap_le_one_sub_abs m)
  have hma : -m ≤ |m| ∧ m ≤ |m| := ⟨neg_le_abs m, le_abs_self m⟩
  refine ⟨⟨hml, hmr, hx0, hx1⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ## Sections and active coordinates ((M) Sec. 9.3, l. 2285-2297, and Sec. 9.5, l. 2441-2506) -/

omit [Fintype ι] in
/-- Sections of a Boolean function are Boolean. -/
theorem isBoolean_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (secPlus i f) :=
  fun x => hB (Function.update x i true)

omit [Fintype ι] in
/-- Sections of a Boolean function are Boolean. -/
theorem isBoolean_secMinus (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    IsBoolean (secMinus i f) :=
  fun x => hB (Function.update x i false)

omit [Fintype ι] in
/-- Sections of an increasing function are increasing ((M) l. 2443). -/
theorem monotone_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (secPlus i f) := by
  intro x y hxy
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

omit [Fintype ι] in
/-- Sections of an increasing function are increasing ((M) l. 2443). -/
theorem monotone_secMinus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) :
    Monotone (secMinus i f) := by
  intro x y hxy
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hxy j]

omit [Fintype ι] in
/-- For increasing `f`, `f₋ ≤ f₊` pointwise ((M) l. 2443). -/
theorem secMinus_le_secPlus (i : ι) {f : (ι → Bool) → ℝ} (hmono : Monotone f) (x : ι → Bool) :
    secMinus i f x ≤ secPlus i f x := by
  apply hmono
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

omit [Fintype ι] in
/-- `s_i f = (f₊ + f₋) / 2`. -/
theorem secS_eq_secPlus_add_secMinus (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secS i f x = (secPlus i f x + secMinus i f x) / 2 :=
  rfl

omit [Fintype ι] in
/-- `d_i f = (f₊ - f₋) / 2`. -/
theorem secD_eq_secPlus_sub_secMinus (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    secD i f x = (secPlus i f x - secMinus i f x) / 2 :=
  rfl

private lemma E_secD_eq_fc (i : ι) (f : (ι → Bool) → ℝ) :
    E (secD i f) = fc f {i} := by
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi {i} x)]
  congr 1
  funext x
  simp only [secS, secD, chi_singleton, Function.update_self, sgn, if_true,
    Bool.false_eq_true, if_false]
  ring

/-- The section means `E f₋ = E f - f̂({i})` and `E f₊ = E f + f̂({i})` ((M) Lemma 9.4, l. 2295-2296, 2307-2308). -/
theorem E_secMinus_and_secPlus (i : ι) (f : (ι → Bool) → ℝ) :
    E (secMinus i f) = E f - fc f {i} ∧ E (secPlus i f) = E f + fc f {i} := by
  have hS := Compression.E_secS i f
  have hD := E_secD_eq_fc i f
  have hm : secMinus i f = fun x => secS i f x + (-1 : ℝ) * secD i f x := by
    funext x; unfold secS secD secMinus; ring
  have hp : secPlus i f = fun x => secS i f x + secD i f x := by
    funext x; unfold secS secD secPlus; ring
  refine ⟨?_, ?_⟩
  · rw [hm, E_add, E_smul, hS, hD]; ring
  · rw [hp, E_add, hS, hD]

/-- For increasing `f`, coordinate `i` is active iff `f̂({i}) > 0` ((M) Proof of Lemma 9.4, l. 2296-2297). -/
theorem isActive_iff_fc_pos {f : (ι → Bool) → ℝ} (hmono : Monotone f) (i : ι) :
    IsActive f i ↔ 0 < fc f {i} := by
  rw [← E_secD_eq_fc]
  have hnn : ∀ x, 0 ≤ secD i f x := fun x => by
    have := secMinus_le_secPlus i hmono x
    unfold secMinus secPlus at this
    unfold secD
    linarith
  constructor
  · rintro ⟨x₀, hx₀⟩
    have hlt : 0 < secD i f x₀ := by
      have hle := secMinus_le_secPlus i hmono x₀
      unfold secMinus secPlus at hle
      unfold secD
      have : f (Function.update x₀ i false) < f (Function.update x₀ i true) :=
        lt_of_le_of_ne hle hx₀.symm
      linarith
    calc (0 : ℝ) = E (fun _ : ι → Bool => 0) := (E_const 0).symm
      _ < E (secD i f) := E_lt_of_le_of_lt hnn x₀ hlt
  · intro hpos
    by_contra hna
    have hna' : ∀ x, f (Function.update x i true) = f (Function.update x i false) :=
      fun x => by_contra fun h => hna ⟨x, h⟩
    have hzero : secD i f = fun _ => 0 := by
      funext x; unfold secD; rw [hna' x, sub_self, zero_div]
    rw [hzero, E_const] at hpos
    exact lt_irrefl 0 hpos

private lemma activeSet_update_ssubset {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f)
    (b : Bool) : activeSet (fun x => f (Function.update x i b)) ⊂ activeSet f := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, hi, ?_⟩
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, IsActive, not_exists,
      not_not]
    intro x
    simp only [Function.update_idem]
  · intro j hj
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, IsActive] at hj ⊢
    rcases hj with ⟨x, hx⟩
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_idem] at hx
      exact absurd rfl hx
    · refine ⟨Function.update x i b, ?_⟩
      rwa [Function.update_comm hji, Function.update_comm hji] at hx

/-- If `i` is active for `f`, both sections `f₋` and `f₊` have strictly fewer active coordinates than `f`
((M) Proof of Prop. 9.6, l. 2504). -/
theorem card_activeSet_sec_lt {f : (ι → Bool) → ℝ} {i : ι} (hi : i ∈ activeSet f) :
    (activeSet (secMinus i f)).card < (activeSet f).card ∧
      (activeSet (secPlus i f)).card < (activeSet f).card :=
  ⟨Finset.card_lt_card (activeSet_update_ssubset hi false),
    Finset.card_lt_card (activeSet_update_ssubset hi true)⟩

/-! ## (M) Lemma 9.4: choice of a coordinate (l. 2293-2308) -/

private lemma fc_le_one_sub_abs (i : ι) {f : (ι → Bool) → ℝ} (hB : IsBoolean f) :
    fc f {i} ≤ 1 - |E f| := by
  have ⟨hm, hp⟩ := E_secMinus_and_secPlus i f
  have h1 : (-1 : ℝ) ≤ E (secMinus i f) := by
    simpa [E_const] using E_mono (f := fun _ : ι → Bool => (-1 : ℝ)) (g := secMinus i f) fun x => by
      rcases isBoolean_secMinus i hB x with h | h <;> linarith
  have h2 : E (secPlus i f) ≤ 1 := by
    simpa [E_const] using E_mono (f := secPlus i f) (g := fun _ : ι → Bool => (1 : ℝ)) fun x => by
      rcases isBoolean_secPlus i hB x with h | h <;> linarith
  rcases le_total 0 (E f) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

private lemma E_Bool_split (i : ι) (g : Bool → (ι → Bool) → ℝ)
    (hg : ∀ b x v, g b (Function.update x i v) = g b x) :
    E (fun x => g (x i) x) = (E (g true) + E (g false)) / 2 := by
  rw [← Compression.E_secS i (fun x => g (x i) x)]
  have h : secS i (fun x => g (x i) x) =
      fun x => (1 / 2 : ℝ) * (g true x + g false x) := by
    funext x
    simp only [secS, Function.update_self, hg]
    ring
  rw [h, E_smul, E_add]
  ring

private lemma E_lift4 {i0 i1 i2 i3 : ι} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (Φ : Bool → Bool → Bool → Bool → ℝ) :
    E (fun x : ι → Bool => Φ (x i0) (x i1) (x i2) (x i3)) =
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, Φ b0 b1 b2 b3) / 16 := by
  rw [E_Bool_split i0 (fun b0 x => Φ b0 (x i1) (x i2) (x i3))
    (fun b0 x v => by simp [Function.update_of_ne h01.symm, Function.update_of_ne h02.symm,
      Function.update_of_ne h03.symm])]
  rw [E_Bool_split i1 (fun b1 x => Φ true b1 (x i2) (x i3))
    (fun b1 x v => by simp [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm])]
  rw [E_Bool_split i1 (fun b1 x => Φ false b1 (x i2) (x i3))
    (fun b1 x v => by simp [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm])]
  have h2 (b0 b1 : Bool) :
      E (fun x : ι → Bool => Φ b0 b1 (x i2) (x i3)) =
        ((Φ b0 b1 true true + Φ b0 b1 true false) / 2 +
          (Φ b0 b1 false true + Φ b0 b1 false false) / 2) / 2 := by
    rw [E_Bool_split i2 (fun b2 x => Φ b0 b1 b2 (x i3))
      (fun b2 x v => by simp [Function.update_of_ne h23.symm])]
    rw [E_Bool_split i3 (fun b3 _ => Φ b0 b1 true b3) (fun _ _ _ => rfl)]
    rw [E_Bool_split i3 (fun b3 _ => Φ b0 b1 false b3) (fun _ _ _ => rfl)]
    simp only [E_const]
  rw [h2, h2, h2, h2]
  simp only [Fintype.sum_bool]
  ring

private def Z4 (b0 b1 b2 b3 : Bool) : ℝ := sgn b0 + sgn b1 + sgn b2 + sgn b3

/-- (M) Lemma 9.4 (l. 2293-2295): if an increasing Boolean function `f` of mean `m = E f` has at least four
active coordinates, then one of them has first-level coefficient `0 < x = f̂({i}) ≤ b(m)`, and its sections
`f₋, f₊` have means `m - x` and `m + x`. -/
theorem exists_active_coord_le_bcap {f : (ι → Bool) → ℝ} (hB : IsBoolean f) (hmono : Monotone f)
    (hcard : 4 ≤ (activeSet f).card) :
    ∃ i ∈ activeSet f, 0 < fc f {i} ∧ fc f {i} ≤ bcap (E f) ∧
      E (secMinus i f) = E f - fc f {i} ∧ E (secPlus i f) = E f + fc f {i} := by
  have hne0 : (activeSet f).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (activeSet f) (fun i => fc f {i}) hne0
  set s1 := (activeSet f).erase i0
  have hc1 : 3 ≤ s1.card := by rw [Finset.card_erase_of_mem hi0]; omega
  obtain ⟨i1, hi1⟩ := Finset.card_pos.1 (by omega : 0 < s1.card)
  set s2 := s1.erase i1
  have hc2 : 2 ≤ s2.card := by rw [Finset.card_erase_of_mem hi1]; omega
  obtain ⟨i2, hi2⟩ := Finset.card_pos.1 (by omega : 0 < s2.card)
  set s3 := s2.erase i2
  have hc3 : 1 ≤ s3.card := by rw [Finset.card_erase_of_mem hi2]; omega
  obtain ⟨i3, hi3⟩ := Finset.card_pos.1 (by omega : 0 < s3.card)
  have ⟨h10, hi1_0⟩ := Finset.mem_erase.1 hi1
  have ⟨h21, hi2_1⟩ := Finset.mem_erase.1 hi2
  have ⟨h20, hi2_0⟩ := Finset.mem_erase.1 hi2_1
  have ⟨h32, hi3_2⟩ := Finset.mem_erase.1 hi3
  have ⟨h31, hi3_1⟩ := Finset.mem_erase.1 hi3_2
  have ⟨h30, hi3_0⟩ := Finset.mem_erase.1 hi3_1
  have hsum_ge : 4 * fc f {i0} ≤ E (fun x => f x * Z4 (x i0) (x i1) (x i2) (x i3)) := by
    have heq : (fun x => f x * Z4 (x i0) (x i1) (x i2) (x i3)) =
        fun x => (f x * chi {i0} x + f x * chi {i1} x) +
          (f x * chi {i2} x + f x * chi {i3} x) := by
      funext x
      simp only [Z4, chi_singleton]
      ring
    rw [heq, E_add, E_add, E_add]
    change 4 * fc f {i0} ≤ (fc f {i0} + fc f {i1}) + (fc f {i2} + fc f {i3})
    linarith [hmin i0 hi0, hmin i1 hi1_0, hmin i2 hi2_0, hmin i3 hi3_0]
  have hpt0 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤ |Z4 (x i0) (x i1) (x i2) (x i3)| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3))]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3))]
  have hpt1 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤
      2 * f x + |Z4 (x i0) (x i1) (x i2) (x i3) - 2| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3) - 2)]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3) - 2)]
  have hpt2 : ∀ x, f x * Z4 (x i0) (x i1) (x i2) (x i3) ≤
      (-2 : ℝ) * f x + |Z4 (x i0) (x i1) (x i2) (x i3) + 2| := by
    intro x
    rcases hB x with h | h <;> rw [h]
    · linarith [le_abs_self (Z4 (x i0) (x i1) (x i2) (x i3) + 2)]
    · linarith [neg_le_abs (Z4 (x i0) (x i1) (x i2) (x i3) + 2)]
  have hE0 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3)|) = 3 / 2 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hE1 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3) - 2|) = 9 / 4 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3 - 2|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hE2 : E (fun x : ι → Bool => |Z4 (x i0) (x i1) (x i2) (x i3) + 2|) = 9 / 4 := by
    rw [E_lift4 h10.symm h20.symm h30.symm h21.symm h31.symm h32.symm
      (fun b0 b1 b2 b3 => |Z4 b0 b1 b2 b3 + 2|)]
    norm_num [Fintype.sum_bool, Z4, sgn]
  have hb0 : fc f {i0} ≤ 3 / 8 := by
    have := hsum_ge.trans (E_mono hpt0)
    linarith
  have hb1 : fc f {i0} ≤ 9 / 16 - |E f| / 2 := by
    have hm1 := hsum_ge.trans (E_mono hpt1)
    have hm2 := hsum_ge.trans (E_mono hpt2)
    rw [E_add, E_smul, hE1] at hm1
    rw [E_add, E_smul, hE2] at hm2
    rcases le_total 0 (E f) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hi0_act : IsActive f i0 := by
    classical exact (Finset.mem_filter.1 hi0).2
  refine ⟨i0, hi0, (isActive_iff_fc_pos hmono i0).1 hi0_act, ?_, E_secMinus_and_secPlus i0 f⟩
  unfold bcap
  exact le_min (le_min hb0 hb1) (fc_le_one_sub_abs i0 hB)

end QStab.Sec9


