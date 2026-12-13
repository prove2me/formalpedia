-- Prove2me | Definitions.hex_16.hex_71.Def_YuHalf_ChainBundle03
-- name    : YuHalf_ChainBundle03
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T01:40:26.167632+00:00
-- url     : https://prove2.me/theorems/16712245-4adc-50d9-b319-ea1e48ef7035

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

import Mathlib.Data.Finset.Erase

import Mathlib.Order.Defs.LinearOrder

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Algebra.Category.CommBialgCat

import Mathlib.Tactic.FunProp

import Mathlib.Tactic.IntervalCases

import Mathlib.Algebra.Algebra.Operations

import Mathlib.Algebra.EuclideanDomain.Basic

import Mathlib.Algebra.Order.AbsoluteValue.Basic

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

import Mathlib.Algebra.Order.Ring.Canonical

import Mathlib.Algebra.Ring.Submonoid.Pointwise

import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.CategoryTheory.Abelian.NonPreadditive

import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

import Mathlib.Computability.Primrec.Basic

import Mathlib.Data.Int.Cast.Basic

import Mathlib.Data.Nat.Cast.Basic

import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Data.Nat.Cast.Order.Basic

import Mathlib.Data.Nat.Cast.Order.Ring

import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.PFunctor.Multivariate.M

import Mathlib.MeasureTheory.Measure.Sub

import Mathlib.ModelTheory.PartialEquiv

import Mathlib.Order.Filter.Pointwise

import Mathlib.Order.SuccPred.Basic

import Mathlib.Order.SuccPred.WithBot

import Mathlib.RingTheory.FormalGroup.Basic

import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Algebra.Lie.Derivation.Basic

import Mathlib.AlgebraicGeometry.StructureSheaf

import Mathlib.Data.Multiset.Basic

import Mathlib.Order.Defs.PartialOrder

import Mathlib.Order.Filter.Defs

import Mathlib.Order.Hom.Set

import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Order.Interval.Set.Basic

import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Int.Bitwise

import Mathlib.Data.LawfulXor.Equiv

import Definitions.hex_a7.hex_cb.Def_YuHalf_ChainBundle02

import Definitions.hex_2c.hex_0b.Def_YuHalf_ChainBundle01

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
# The asymmetric splitting `G` ((M) Section 9.1 and Lemma 9.2)

Properties of `ψ(x) = D(x) - 1` ((M) Sec. 9.1, l. 2162-2167), the correlation parameter conversions
`r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r` ((M) (9.2), l. 2184-2196), and
(M) Lemma 9.2 (a)-(d) (l. 2230-2276):

* (a) `λ(h) ≥ L_G + U_G = 207/500 > 0` for `h ∈ [0, 1]`, and `G` is continuous on `[0, 1]`;
* (b) `G(p) ≥ 0` on `[0, 1]` and `G(0) = G(1) = 0`;
* (c) `G(p) + G(1 - p) = 2 ψ(2p - 1)` for `p ∈ [0, 1]`;
* (d) endpoint factorizations (9.5)-(9.7) for `y ∈ [0, 1]`:
  `G(y²) = y² N(y)`, `G(y²) = g₀ y² - y³ M(y)`, `G(1 - y²) = y R(y)`, with denominators `1 + c ≥ 1` and
  `1 + h λ(h) ≥ 1`.

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2152-2281.
-/

namespace QStab.Sec9

/-! ## Properties of `ψ = D - 1` ((M) Sec. 9.1, l. 2162-2167) -/

/-- `ψ(-x) = ψ(x)` ((M) l. 2164). -/
theorem psi_neg (x : ℝ) : psi (-x) = psi x := by
  simp only [psi, D_neg]

/-- `ψ(|x|) = ψ(x)` ((M) l. 2164). -/
theorem psi_abs (x : ℝ) : psi |x| = psi x := by
  simp only [psi, D_abs]

/-- `ψ(1) = 0` ((M) l. 2164). -/
theorem psi_one : psi 1 = 0 := by
  norm_num [psi, Spec.D]

/-- `ψ(-1) = 0` ((M) l. 2164). -/
theorem psi_neg_one : psi (-1) = 0 := by
  norm_num [psi, Spec.D]

/-- `ψ(x) ≥ 0` for `x ∈ [-1, 1]` ((M) l. 2164). -/
theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi Spec.D
  have : (1 : ℝ) ≤ 1 + Real.sqrt (1 - x ^ 2) := by linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  linarith [Real.one_le_sqrt.mpr this]

/-- `ψ(x) > 0` for `|x| < 1` ((M) l. 2164, 2434). -/
theorem psi_pos {x : ℝ} (hx : |x| < 1) : 0 < psi x := by
  unfold psi Spec.D
  have hx2 : x ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have : Real.sqrt 1 < Real.sqrt (1 + Real.sqrt (1 - x ^ 2)) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [Real.sqrt_one] at this
  linarith

/-- `ψ` is strictly concave on `[-1, 1]` because `D` is ((M) l. 2164). -/
theorem psi_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (-1) 1) psi := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := D_strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [psi, smul_eq_mul] at h ⊢
  linarith

/-- `ψ` is concave on `[-1, 1]` ((M) l. 2164). -/
theorem psi_concaveOn : ConcaveOn ℝ (Set.Icc (-1) 1) psi :=
  psi_strictConcaveOn.concaveOn

/-- With `p = (1 + x)/2 ∈ [0, 1]`, `ψ(2p - 1) = √p + √(1 - p) - 1` ((M) l. 2165-2167). -/
theorem psi_two_mul_sub_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psi (2 * p - 1) = Real.sqrt p + Real.sqrt (1 - p) - 1 := by
  unfold psi
  rw [D_eq_add_sqrt (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have e1 : (1 + (2 * p - 1)) / 2 = p := by ring
  have e2 : (1 - (2 * p - 1)) / 2 = 1 - p := by ring
  rw [e1, e2]

/-! ## Correlation conversions ((M) (9.2), l. 2184-2196) -/

/-- `(D(ρ))² - 1 = √(1 - ρ²)` for `|ρ| ≤ 1` ((M) (9.2), l. 2188-2191). -/
theorem sq_D_sub_one (ρ : ℝ) : (Spec.D ρ) ^ 2 - 1 = Real.sqrt (1 - ρ ^ 2) := by
  unfold Spec.D
  have : 0 ≤ 1 + Real.sqrt (1 - ρ ^ 2) := by positivity
  rw [Real.sq_sqrt this]
  ring

/-- `4δ(1 - δ) = 1 - ρ²` for `δ = (1 - ρ)/2` ((M) (9.2), l. 2191). -/
theorem four_delta_mul_one_sub (ρ : ℝ) :
    4 * ((1 - ρ) / 2) * (1 - (1 - ρ) / 2) = 1 - ρ ^ 2 := by
  ring

/-- `D(rhoOf r) = r` for `1 ≤ r ≤ √2` ((M) (9.2), l. 2184-2194). -/
theorem D_rhoOf {r : ℝ} (hr0 : 1 ≤ r) (hr1 : r ≤ Real.sqrt 2) : Spec.D (rhoOf r) = r := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_le : r ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (by linarith) hr1 2
    linarith
  have hr2_ge : 1 ≤ r ^ 2 := by nlinarith
  have hsub0 : 0 ≤ r ^ 2 - 1 := by linarith
  have hsub1 : (r ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
  unfold Spec.D rhoOf
  rw [Real.sq_sqrt (by linarith), show 1 - (1 - (r ^ 2 - 1) ^ 2) = (r ^ 2 - 1) ^ 2 by ring,
    Real.sqrt_sq hsub0, show 1 + (r ^ 2 - 1) = r ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- `rhoOf (D ρ) = ρ` for `0 ≤ ρ ≤ 1` ((M) (9.2), l. 2184-2194). -/
theorem rhoOf_D {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : rhoOf (Spec.D ρ) = ρ := by
  unfold rhoOf
  rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith), show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring,
    Real.sqrt_sq hρ0]

/-- For `1 < r < √2`, `0 < rhoOf r < 1` ((M) l. 2194). -/
theorem rhoOf_mem_Ioo {r : ℝ} (hr0 : 1 < r) (hr1 : r < Real.sqrt 2) :
    0 < rhoOf r ∧ rhoOf r < 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_lt : r ^ 2 < 2 := by
    have := pow_lt_pow_left₀ hr1 (by linarith) (by decide : 2 ≠ 0)
    linarith
  have hr2_gt : 1 < r ^ 2 := by nlinarith
  have hsq_pos : 0 < (r ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hsq_lt : (r ^ 2 - 1) ^ 2 < 1 := by nlinarith
  unfold rhoOf
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  calc Real.sqrt (1 - (r ^ 2 - 1) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

/-! ## (M) Lemma 9.2 (a)-(d): properties of the splitting `G` (l. 2230-2276) -/

/-- `0 ≤ h(p)` for all `p` ((M) l. 2226). -/
theorem hfun_nonneg (p : ℝ) : 0 ≤ hfun p := by
  unfold hfun; positivity

/-- `h(p) ≤ 1` for `p ∈ [0, 1]` ((M) l. 2226, 2247). -/
theorem hfun_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : hfun p ≤ 1 := by
  have _ := And.intro hp0 hp1
  unfold hfun
  have hle : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (2 * p - 1)]
  linarith

/-- `h(1 - p) = h(p)` ((M) l. 2251). -/
theorem hfun_symm (p : ℝ) : hfun (1 - p) = hfun p := by
  unfold hfun
  congr 2
  ring

/-- (M) Lemma 9.2(a) (l. 2230, 2247): `λ(h) ≥ L_G + U_G = 207/500 > 0` for `h ∈ [0, 1]`. -/
theorem lam_ge {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : (LG : ℝ) + (UG : ℝ) ≤ lam h := by
  have _ := hh0
  unfold lam LG UG VG
  push_cast
  nlinarith [sq_nonneg h]

/-- (M) Lemma 9.2(a) (l. 2230): `λ(h) > 0` for `h ∈ [0, 1]`. -/
theorem lam_pos {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : 0 < lam h := by
  have := lam_ge hh0 hh1
  unfold LG UG at this
  push_cast at this
  linarith

/-- Denominator bound `1 ≤ 1 + h(p) λ(h(p))` for `p ∈ [0, 1]` ((M) l. 2249, 2274). -/
theorem one_le_one_add_hfun_lam {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + hfun p * lam (hfun p) := by
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hlam := (lam_pos hh0 hh1).le
  nlinarith

/-- (M) Lemma 9.2(a) (l. 2230-2231): `G` is continuous on `[0, 1]`. -/
theorem continuousOn_G : ContinuousOn G (Set.Icc 0 1) := by
  have hpsi : Continuous (fun p : ℝ => psi (2 * p - 1)) := by
    unfold psi Spec.D; fun_prop
  have hh : Continuous hfun := by
    unfold hfun; fun_prop
  have hlam : Continuous (fun p : ℝ => lam (hfun p)) := by
    unfold lam; fun_prop
  have hnum : Continuous (fun p : ℝ => 2 * p + hfun p * lam (hfun p)) := by fun_prop
  have hden : Continuous (fun p : ℝ => 1 + hfun p * lam (hfun p)) := by fun_prop
  exact hpsi.continuousOn.mul (hnum.continuousOn.div hden.continuousOn
    fun p hp => by linarith [one_le_one_add_hfun_lam hp.1 hp.2])

/-- (M) Lemma 9.2(b) (l. 2232, 2249-2250): `G(p) ≥ 0` for `p ∈ [0, 1]`. -/
theorem G_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G p := by
  unfold G
  have hpsi := psi_nonneg (2 * p - 1)
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hlam := (lam_pos hh0 hh1).le
  positivity

/-- (M) Lemma 9.2(b) (l. 2232): `G(0) = 0`. -/
theorem G_zero : G 0 = 0 := by
  unfold G hfun
  simp [psi_neg_one]

/-- (M) Lemma 9.2(b) (l. 2232): `G(1) = 0`. -/
theorem G_one : G 1 = 0 := by
  unfold G hfun
  norm_num [psi_one]

/-- (M) Lemma 9.2(c) (l. 2233, 2251-2253): `G(p) + G(1 - p) = 2 ψ(2p - 1)` for `p ∈ [0, 1]`. -/
theorem G_add_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G p + G (1 - p) = 2 * psi (2 * p - 1) := by
  have hden : 0 < 1 + hfun p * lam (hfun p) := by linarith [one_le_one_add_hfun_lam hp0 hp1]
  have hpsi : psi (2 * (1 - p) - 1) = psi (2 * p - 1) := by
    rw [show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, psi_neg]
  unfold G
  rw [hfun_symm, hpsi]
  field_simp [hden.ne']
  ring

private lemma hfun_sq_eq_hy {y : ℝ} (hy0 : 0 ≤ y) : hfun (y ^ 2) = hy y := by
  unfold hfun hy cy
  rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0, mul_assoc]

private lemma psi_sq_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    psi (2 * y ^ 2 - 1) = y * ay y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  rw [psi_two_mul_sub_one (sq_nonneg y) hy2, Real.sqrt_sq hy0]
  unfold ay
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  change y + cy y - 1 = y * (1 - y / (1 + cy y))
  field_simp [h1c]
  linear_combination hc2

/-- (M) Lemma 9.2(d) (9.5) (l. 2236-2237, 2254-2256): `G(y²) = y² N(y)` for `y ∈ [0, 1]`. -/
theorem G_sq_eq_N {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (y ^ 2) = y ^ 2 * Nfun y := by
  unfold G Nfun etay
  rw [psi_sq_eq hy0 hy1, hfun_sq_eq_hy hy0]
  unfold hy
  ring

/-- (M) Lemma 9.2(d) (l. 2256-2270): `2 L_G - N(y) = y M(y)` for `y ∈ [0, 1]`. -/
theorem two_LG_sub_N_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * (LG : ℝ) - Nfun y = y * Mfun y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  have hden : 1 + hy y * lam (hy y) ≠ 0 := by
    rw [← hfun_sq_eq_hy hy0]
    linarith [one_le_one_add_hfun_lam (sq_nonneg y) hy2]
  have heta : (1 + hy y * lam (hy y)) * etay y = 1 :=
    mul_one_div_cancel hden
  have hcy : 1 - cy y = y ^ 2 / (1 + cy y) := by
    rw [eq_div_iff h1c]; linear_combination -hc2
  unfold Nfun Mfun ay lam hy
  unfold hy lam at heta
  linear_combination -(2 * (LG : ℝ)) * heta + (2 * (LG : ℝ) * etay y) * hcy

/-- (M) Lemma 9.2(d) (9.6) (l. 2238-2243, 2256-2270): `G(y²) = g₀ y² - y³ M(y)` for `y ∈ [0, 1]`. -/
theorem G_sq_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (y ^ 2) = (g0 : ℝ) * y ^ 2 - y ^ 3 * Mfun y := by
  rw [G_sq_eq_N hy0 hy1]
  have h := two_LG_sub_N_eq_M hy0 hy1
  have hg : (g0 : ℝ) = 2 * (LG : ℝ) := by unfold g0 LG; push_cast; ring
  rw [hg]
  linear_combination -y ^ 2 * h

/-- (M) Lemma 9.2(d) (9.7) (l. 2244, 2271-2272): `G(1 - y²) = y R(y)` for `y ∈ [0, 1]`. -/
theorem G_one_sub_sq_eq_R {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (1 - y ^ 2) = y * Rfun y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hpsi : psi (2 * (1 - y ^ 2) - 1) = y * ay y := by
    rw [show 2 * (1 - y ^ 2) - 1 = -(2 * y ^ 2 - 1) by ring, psi_neg, psi_sq_eq hy0 hy1]
  have hh : hfun (1 - y ^ 2) = hy y := by rw [hfun_symm, hfun_sq_eq_hy hy0]
  unfold G Rfun etay
  rw [hpsi, hh, ← hc2]
  unfold hy
  ring

/-- (M) Lemma 9.2(d) (l. 2245-2246, 2274-2275): denominators `1 + c(y) ≥ 1` and
`1 + h(y) λ(h(y)) ≥ 1` for `y ∈ [0, 1]`. -/
theorem denom_ge_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ 1 + cy y ∧ 1 ≤ 1 + hy y * lam (hy y) := by
  refine ⟨by unfold cy; linarith [Real.sqrt_nonneg (1 - y ^ 2)], ?_⟩
  rw [← hfun_sq_eq_hy hy0]
  exact one_le_one_add_hfun_lam (sq_nonneg y) (by nlinarith)

end QStab.Sec9

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Profile.NewtonOk`: Certified `ok = true` & `invV = true` of `YValLeft` Near the Collar

Proves `YValLeft_ok_invV_near_collar`: for every exact radius-0 ball `p : B` with `p.ok = true`
and `cA1.M - 2 ≤ p.M ≤ cA2.M + 2` (`p.mid ∈ [1/256 - 2·2⁻⁹⁶, 1/4 + 2·2⁻⁹⁶]`),
`(YValLeft p).ok = true` and `B.invV (YValLeft p) = true`.
-/

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

/-! ## 1. Elementary Bounds on `exp` and Root Range `[47/100, 189/100]` -/

theorem exp_neg_ge_of_le_37_10 {u : ℝ} (hu : u ≤ 37 / 10) :
    (1 / 64 : ℝ) ≤ Real.exp (-u) := by
  have h1 : 1 - u / 32 ≤ Real.exp (-u / 32) := by
    linarith [Real.add_one_le_exp (-u / 32)]
  have hbase : (283 / 320 : ℝ) ≤ 1 - u / 32 := by linarith
  have hpow : (283 / 320 : ℝ) ^ 32 ≤ (Real.exp (-u / 32)) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) (hbase.trans h1) 32
  have hexp : (Real.exp (-u / 32)) ^ 32 = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hnum : (1 / 64 : ℝ) ≤ (283 / 320 : ℝ) ^ 32 := by norm_num
  exact hnum.trans (hpow.trans_eq hexp)

theorem exp_le_one_add_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + 2 * v := by
  have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have hpos : 0 < 1 - v := by linarith
  have hmul : 1 ≤ (1 - v) * (1 + 2 * v) := by nlinarith
  have hexp : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp v * (1 - v) ≤ (1 + 2 * v) * (1 - v) := by
    calc Real.exp v * (1 - v)
        ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
      _ = 1 := hexp
      _ ≤ (1 + 2 * v) * (1 - v) := by linarith
  exact le_of_mul_le_mul_right hle hpos

theorem erfInt_two_lt_nine_tenths : erfInt_real_aux 2 < 9 / 10 := by
  have hlt : B.lt (erfInt32 B.two) (B.ofRat 9 10) = true := by decide +kernel
  exact B.lt_sound hlt (Bmem_erfInt32_aux Bmem_two) (by simpa using Bmem_ofRat 9 10)

theorem erfInt_47_100_bounds :
    43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000 := by
  have h1 : B.lt (B.ofRat 43 100) (erfInt32 (B.ofRat 47 100)) = true := by decide +kernel
  have h2 : B.lt (erfInt32 (B.ofRat 47 100)) (B.ofRat 442 1000) = true := by decide +kernel
  exact ⟨B.lt_sound h1 (by simpa using Bmem_ofRat 43 100)
      (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100)),
    B.lt_sound h2 (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100))
      (by simpa using Bmem_ofRat 442 1000)⟩

theorem erfInt_89_100_gt : (69 / 100 : ℝ) < erfInt_real_aux (89 / 100) := by
  have hlt : B.lt (B.ofRat 69 100) (erfInt32 (B.ofRat 89 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 69 100)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 89 100))

theorem erfInt_191_100_gt : (8794 / 10000 : ℝ) < erfInt_real_aux (191 / 100) := by
  have hlt : B.lt (B.ofRat 8794 10000) (erfInt32 (B.ofRat 191 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 8794 10000)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 191 100))

theorem e_ext_collar_bounds {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96) :
    47 / 100 ≤ e_ext c ∧ e_ext c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000 := by
  have hc_lo : 3 / 1024 ≤ c := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hc_hi : c ≤ 1021 / 1024 := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hspec := (e_ext_spec hc_lo hc_hi).2
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hsp_lo : (1772 / 1000 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsp_hi : Real.sqrt Real.pi ≤ (1772454 / 1000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772454 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have ht_lo : (442 / 1000 : ℝ) ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have h1m2c : (1 / 2 - 4 / 2 ^ 96 : ℝ) ≤ 1 - 2 * c := by linarith
    have hnn : (0 : ℝ) ≤ 1 / 2 - 4 / 2 ^ 96 := by norm_num
    have h1 : (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) ≤
        (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
      mul_le_mul (by linarith) h1m2c hnn (by positivity)
    have hnum : (442 / 1000 : ℝ) ≤ (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) := by norm_num
    exact hnum.trans h1
  have ht_hi : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ (8794 / 10000 : ℝ) := by
    have h1m2c : 1 - 2 * c ≤ (127 / 128 + 4 / 2 ^ 96 : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ 1 - 2 * c := by
      have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
      linarith
    have h1 : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤
        (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) :=
      mul_le_mul (by linarith) h1m2c hnn (by norm_num)
    have hnum : (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) ≤ 8794 / 10000 := by
      norm_num
    exact h1.trans hnum
  have herf47 := erfInt_47_100_bounds.2
  have herf191 := erfInt_191_100_gt
  refine ⟨?_, ?_, ht_lo, ht_hi⟩
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)

theorem sub_erfInt_mono {a b : ℝ} (hab : a ≤ b) :
    a - erfInt_real_aux a ≤ b - erfInt_real_aux b := by
  let g : ℝ → ℝ := fun s => s - erfInt_real_aux s
  have hg : ∀ s : ℝ, HasDerivAt g (1 - Real.exp (-(s ^ 2))) s :=
    fun s => (hasDerivAt_id s).sub (erfInt_hasDerivAt s)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ _ => ⟨_, hg s, by
      have : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
      linarith⟩)
  dsimp only [g] at hle
  exact hle

/-! ## 2. Radius & Validity Bounds for `Ball96`, `erfInt32`, and `expNeg32` -/

private theorem nat_shl_eq (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n
private theorem nat_shr_eq (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n
private theorem nat_div_eq (x y : ℕ) : Nat.div x y = x / y := rfl

private theorem abs_le_abs_sub_add (m x : ℝ) : |m| ≤ |x - m| + |x| := by
  simpa [abs_sub_comm] using abs_add_le (m - x) x

private theorem abs_one_sub_le (x : ℝ) : |1 - x| ≤ 1 + |x| := by
  calc |1 - x| = |1 + (-x)| := by rw [sub_eq_add_neg]
    _ ≤ |1| + |-x| := abs_add_le 1 (-x)
    _ = 1 + |x| := by rw [abs_one, abs_neg]

private theorem nonneg_of_zero_le {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf) :
    B.nonneg x = true := by
  have hle := le_true_of_ubOf_le_lbOf B.zero_exact.1 hok (by rw [B.zero_exact.2.2]; exact hlb)
  unfold B.le at hle; unfold B.nonneg
  simp only [B.zero, hok, band, Nat.add_eq, Nat.zero_add] at hle ⊢
  exact hle

private theorem cO_eq : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
private theorem cO2_eq : (B.cO2 : ℝ) = 2 * 2 ^ 192 := by unfold B.cO2; norm_num
private theorem cS_eq : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
private theorem cC_eq : (B.cC : ℝ) = 2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96 := by
  unfold B.cC; norm_num

private theorem am_eq_abs_mid (a : B) : (B.am a : ℝ) / 2 ^ 96 = |a.mid| := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.am B.mid
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a.M B.cO with h | h
  · have hR : (a.M : ℝ) ≤ 2 ^ 192 := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonpos (by linarith)]
    ring
  · have hR : (2 : ℝ) ^ 192 ≤ a.M := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonneg (by linarith)]

theorem B_sub_ok_rad {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024) :
    (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hbM : b.M ≤ B.cO2 := by
    have h1 : (b.M : ℝ) - 2 ^ 192 ≤ 1024 * 2 ^ 96 := by
      have := (abs_le.mp hb).2; unfold B.mid at this; exact (div_le_iff₀ hS).mp this
    have h2 : (b.M : ℝ) ≤ (B.cO2 : ℝ) := by
      rw [cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  have haM : B.cO ≤ a.M + (B.cO2 - b.M) := by
    have h1 : -1024 * 2 ^ 96 ≤ ((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192) := by
      have := (abs_le.mp hab).1; unfold B.mid at this
      have hdiv : -1024 ≤ (((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192)) / 2 ^ 96 := by linarith
      have := (le_div_iff₀ hS).mp hdiv; linarith
    have h2 : (B.cO : ℝ) ≤ ((a.M + (B.cO2 - b.M) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hbM, cO_eq, cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  refine ⟨rfl, ?_⟩
  unfold B.sub B.subR B.addR B.negR B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le hbM, Nat.sub_eq_zero_of_le haM,
    Nat.add_zero, Nat.cast_add]
  ring

private theorem B_rad_nonneg (a : B) : 0 ≤ a.rad := by
  unfold B.rad; positivity

private theorem cO_le_add_of_add_le {cO M R : ℕ} (h : cO + R ≤ M) : cO ≤ M + R := by
  omega

private theorem loNat_le_hiNat (a : B) : B.loNat a ≤ B.hiNat a := by
  unfold B.loNat B.hiNat
  simp only [Nat.sub_eq, Nat.add_eq]
  generalize B.cO = cO_n
  omega

private theorem sub_le_add_nat (x y : ℕ) : Nat.sub x y ≤ Nat.add x y := by
  simp only [Nat.sub_eq, Nat.add_eq]; omega

private theorem natMax_mid_le {lo hi mid : ℕ} (hm : mid = (lo + hi + 1) / 2) :
    B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 := by
  unfold B.natMax
  cases Nat.blt (Nat.sub mid lo) (Nat.sub hi mid) <;>
    (simp only [bsel_true, bsel_false, Nat.sub_eq]; omega)

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem mk_rad_zero (m : ℕ) (k : Bool) : (B.mk m 0 k).rad = 0 := by
  change ((0 : ℕ) : ℝ) / 2 ^ 96 = 0
  rw [Nat.cast_zero, zero_div]

private theorem fromNonnegBounds_eq (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem sqR_eq (a : B) (k : Bool) :
    B.sqR a k =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          k) := rfl

private theorem sqR_ok (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (congrArg B.ok (sqR_eq a k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem mul_eq_bsel (a b : B) :
    B.mul a b = bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
      (B.mulNonnegR a b (band a.ok b.ok)) (B.mulR a b (band a.ok b.ok)) := rfl

theorem B_mul_ok (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq_bsel a b)).trans
    (bsel_ok_same _ _ _ (band a.ok b.ok) (mulNonnegR_ok a b _) rfl)

theorem B_div_ok (a b : B) : (B.div a b).ok = band a.ok (band b.ok (B.invV b)) :=
  B_mul_ok a (B.inv b)

private theorem shr_bounds_nat (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [nat_shr_eq]
  have h1 : (x / 2 ^ n) * 2 ^ n ≤ x := Nat.div_mul_le_self x (2 ^ n)
  have h2 : x ≤ (x / 2 ^ n) * 2 ^ n + 2 ^ n :=
    (Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (pow_pos (by decide : 0 < 2) n)).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

private theorem div_bounds_nat (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d := by
  have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x ≤ (x / d) * d + d := (Nat.lt_div_mul_add (a := x) (b := d) hd).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

theorem B_mul_ok_rad {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512) :
    (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hb_rad_nn : 0 ≤ b.rad := B_rad_nonneg b
  refine ⟨B_mul_ok a b, ?_⟩
  unfold B.mul
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [bsel_false]
    unfold B.mulR B.rad
    have hno_uf : Nat.shiftLeft (Nat.add a.M b.M) 192 ≤ Nat.add (Nat.mul a.M b.M) B.cC := by
      simp only [Nat.add_eq, Nat.mul_eq]
      have ha_abs : |(a.M : ℝ) - 2 ^ 192| ≤ 8 * 2 ^ 96 := by
        have h1 : |a.mid| ≤ 8 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hb_abs' : |(b.M : ℝ) - 2 ^ 192| ≤ 512 * 2 ^ 96 := by
        have h1 : |b.mid| ≤ 512 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hprod : -4096 * (2 ^ 96 : ℝ) ^ 2 ≤ ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) := by
        have hle : |((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192)| ≤ 4096 * (2 ^ 96 : ℝ) ^ 2 := by
          rw [abs_mul]
          calc |(a.M : ℝ) - 2 ^ 192| * |(b.M : ℝ) - 2 ^ 192|
              ≤ (8 * 2 ^ 96) * (512 * 2 ^ 96) :=
                mul_le_mul ha_abs hb_abs' (abs_nonneg _) (by positivity)
            _ = 4096 * (2 ^ 96) ^ 2 := by ring
        linarith [(abs_le.mp hle).1]
      have hreal : ((Nat.shiftLeft (a.M + b.M) 192 : ℕ) : ℝ) ≤ ((a.M * b.M + B.cC : ℕ) : ℝ) := by
        rw [nat_shl_eq]
        push_cast
        rw [cC_eq]
        have hid : (a.M : ℝ) * b.M + (2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96) -
            ((a.M : ℝ) + b.M) * 2 ^ 192 =
            ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) + 2 ^ 192 * 2 ^ 96 := by ring
        have hbig : (4096 : ℝ) * (2 ^ 96) ^ 2 ≤ 2 ^ 192 * 2 ^ 96 := by norm_num
        linarith
      exact (Nat.cast_le (α := ℝ)).mp hreal
    have hsub0 : Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) B.cC) = 0 :=
      Nat.sub_eq_zero_of_le hno_uf
    have hshr0 : Nat.shiftRight 0 96 = 0 := by rw [nat_shr_eq, Nat.zero_div]
    dsimp only []
    rw [hsub0, hshr0]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.add_zero]
    have hdiv : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) ≤
        ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS]
      exact (shr_bounds_nat _ 96).1
    have ham_a : (B.am a : ℝ) / 2 ^ 96 ≤ A := by rw [am_eq_abs_mid]; linarith
    have ham_b : ((B.am b : ℝ) + b.R) / 2 ^ 96 ≤ K := by
      have : ((B.am b : ℝ) + b.R) / 2 ^ 96 = |b.mid| + b.rad := by
        rw [add_div, am_eq_abs_mid]; rfl
      linarith
    have hdiv' : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) / 2 ^ 96 ≤
        ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 := by
      have hcast : ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) =
          (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by push_cast; ring
      rw [← hcast]
      exact div_le_div_of_nonneg_right hdiv hS.le
    have hnum : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 ≤
        A * ((b.R : ℝ) / 2 ^ 96) + K * ((a.R : ℝ) / 2 ^ 96) := by
      have heq : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 =
          ((B.am a : ℝ) / 2 ^ 96) * ((b.R : ℝ) / 2 ^ 96) +
          (((B.am b : ℝ) + b.R) / 2 ^ 96) * ((a.R : ℝ) / 2 ^ 96) := by ring
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_right ham_a hb_rad_nn)
        (mul_le_mul_of_nonneg_right ham_b ha_rad_nn)
    have h34 : (3 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 := by norm_num
    rw [Nat.cast_add, Nat.cast_ofNat, add_div]
    linarith
  · rw [bsel_true]
    obtain ⟨hnna, hnnb⟩ := band_eq_true_iff.mp hnn
    have ha_ge : B.cO + a.R ≤ a.M := by
      unfold B.isNonnegRaw at hnna
      cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt a.M (B.cO + a.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      · rw [hblt] at hnna; cases hnna
    have hb_ge : B.cO + b.R ≤ b.M := by
      unfold B.isNonnegRaw at hnnb
      cases hblt : Nat.blt b.M (Nat.add B.cO b.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt b.M (B.cO + b.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      · rw [hblt] at hnnb; cases hnnb
    unfold B.mulNonnegR; dsimp only []
    cases hzero : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [bsel_false]
      unfold B.fromNonnegBounds B.rad; dsimp only []
      generalize hlo_def : Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96 = lo
      generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1 = hi
      generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
      have hlo_le_hi : lo ≤ hi := by
        rw [← hlo_def, ← hhi_def]
        simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
        exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul (loNat_le_hiNat a) (loNat_le_hiNat b))) (Nat.le_succ _)
      have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
        natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
      clear hmid_def
      have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
          ((hi : ℝ) - lo + 1) / 2 := by
        have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans (Nat.div_mul_le_self _ 2))
        push_cast at hc
        rw [Nat.cast_sub hlo_le_hi] at hc
        linarith
      have hlo_lb : ((B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 - 1 ≤ lo := by
        rw [← hlo_def]; simp only [Nat.mul_eq]
        have hs := (shr_bounds_nat (Nat.mul (B.loNat a) (B.loNat b)) 96).2
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        rw [div_sub_one hS.ne', div_le_iff₀ hS]
        linarith
      have hhi_ub : (hi : ℝ) ≤ ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 + 1 := by
        rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
        have hs := (shr_bounds_nat (Nat.mul (B.hiNat a) (B.hiNat b)) 96).1
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        have h1 : ((Nat.shiftRight (B.hiNat a * B.hiNat b) 96 : ℕ) : ℝ) ≤
            ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 := (le_div_iff₀ hS).mpr hs
        linarith
      clear hlo_def hhi_def
      have hdiff_ab : (B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b =
          2 * a.R * B.hiNat b + 2 * b.R * B.loNat a := by
        have hla : (B.loNat a : ℝ) = (a.M : ℝ) - B.cO - a.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub ha_ge]; push_cast; ring
        have hha : (B.hiNat a : ℝ) = (a.M : ℝ) - B.cO + a.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le ha_ge)]; push_cast; ring
        have hlb : (B.loNat b : ℝ) = (b.M : ℝ) - B.cO - b.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub hb_ge]; push_cast; ring
        have hhb : (B.hiNat b : ℝ) = (b.M : ℝ) - B.cO + b.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge)]; push_cast; ring
        rw [hla, hha, hlb, hhb]; ring
      have hloA_le : (B.loNat a : ℝ) / 2 ^ 96 ≤ A := by
        have hla : (B.loNat a : ℝ) / 2 ^ 96 = a.mid - a.rad := by
          unfold B.loNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub ha_ge, Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self a.mid]
      have hhiB_le : (B.hiNat b : ℝ) / 2 ^ 96 ≤ K := by
        have hhb : (B.hiNat b : ℝ) / 2 ^ 96 = b.mid + b.rad := by
          unfold B.hiNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge), Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self b.mid]
      have hmid_step : ((hi : ℝ) - lo + 1) / 2 ≤ K * a.R + A * b.R + 3 / 2 := by
        have h1 : (hi : ℝ) - lo ≤ ((B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 + 2 := by
          linarith [hlo_lb, hhi_ub]
        rw [hdiff_ab] at h1
        have h2 : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 ≤
            2 * K * a.R + 2 * A * b.R := by
          have heq : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 =
              2 * a.R * ((B.hiNat b : ℝ) / 2 ^ 96) + 2 * b.R * ((B.loNat a : ℝ) / 2 ^ 96) := by ring
          rw [heq]; nlinarith only [hhiB_le, hloA_le, Nat.cast_nonneg (α := ℝ) a.R, Nat.cast_nonneg (α := ℝ) b.R]
        linarith
      have hfin := div_le_div_of_nonneg_right (hrad_real.trans hmid_step) hS.le
      have heq_rhs : (K * (a.R : ℝ) + A * b.R + 3 / 2) / 2 ^ 96 =
          A * b.rad + K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
      rw [heq_rhs] at hfin
      linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 by norm_num]
    · rw [bsel_true, mk_rad_zero]
      have hA0 : 0 ≤ A := le_trans (by positivity) hA
      have hK0 : 0 ≤ K := le_trans (by positivity) hK
      positivity

theorem B_sq_ok_rad {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K) :
    (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  refine ⟨sqR_ok a a.ok, ?_⟩
  unfold B.sq B.sqR; dsimp only []
  generalize hloAbs_def : Nat.sub (B.am a) a.R = loAbs
  generalize hhiAbs_def : Nat.add (B.am a) a.R = hiAbs
  cases Nat.beq hiAbs 0
  · rw [bsel_false]; unfold B.fromNonnegBounds B.rad; dsimp only []
    generalize hlo_def : Nat.shiftRight (Nat.mul loAbs loAbs) 96 = lo
    generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 96) 1 = hi
    generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
    have hlo_le_hi : lo ≤ hi := by
      have h1 : loAbs ≤ hiAbs := by rw [← hloAbs_def, ← hhiAbs_def]; exact sub_le_add_nat _ _
      rw [← hlo_def, ← hhi_def]; simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
      exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul h1 h1)) (Nat.le_succ _)
    have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
      natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
    clear hmid_def
    have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
        ((hi : ℝ) - lo + 1) / 2 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans (Nat.div_mul_le_self _ 2))
      push_cast at hc
      rw [Nat.cast_sub hlo_le_hi] at hc
      linarith
    have hlo_lb : ((loAbs : ℝ) * loAbs) / 2 ^ 96 - 1 ≤ lo := by
      rw [← hlo_def]; simp only [Nat.mul_eq]
      have hs := (shr_bounds_nat (Nat.mul loAbs loAbs) 96).2
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      rw [div_sub_one hS.ne', div_le_iff₀ hS]
      linarith
    have hhi_ub : (hi : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 + 1 := by
      rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
      have hs := (shr_bounds_nat (Nat.mul hiAbs hiAbs) 96).1
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      have h1 : ((Nat.shiftRight (hiAbs * hiAbs) 96 : ℕ) : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 :=
        (le_div_iff₀ hS).mpr hs
      linarith
    clear hlo_def hhi_def
    have hsq_diff : (hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs ≤ 4 * a.R * hiAbs := by
      rcases le_total (B.am a) a.R with hle | hle
      · have h0 : loAbs = 0 := by rw [← hloAbs_def]; exact Nat.sub_eq_zero_of_le hle
        have hhi_le : (hiAbs : ℝ) ≤ 2 * a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
          have : (B.am a : ℝ) ≤ a.R := (Nat.cast_le (α := ℝ)).mpr hle
          linarith
        rw [h0, Nat.cast_zero, zero_mul, sub_zero]; nlinarith only [hhi_le, Nat.cast_nonneg (α := ℝ) hiAbs]
      · have hlo_cast : (loAbs : ℝ) = (B.am a : ℝ) - a.R := by
          rw [← hloAbs_def]; simp only [Nat.sub_eq, Nat.cast_sub hle]
        have hhi_cast : (hiAbs : ℝ) = (B.am a : ℝ) + a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
        rw [hlo_cast, hhi_cast]; nlinarith only [Nat.cast_nonneg (α := ℝ) a.R]
    have hhi_K : (hiAbs : ℝ) / 2 ^ 96 ≤ K := by
      have : (hiAbs : ℝ) / 2 ^ 96 = |a.mid| + a.rad := by
        rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add, add_div, am_eq_abs_mid]; rfl
      linarith
    clear hloAbs_def hhiAbs_def
    have hstep : ((hi : ℝ) - lo + 1) / 2 ≤ 2 * K * a.R + 3 / 2 := by
      have h1 : (hi : ℝ) - lo ≤ ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 + 2 := by linarith
      have h2 : ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 ≤ 4 * K * a.R := by
        calc ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96
            ≤ (4 * (a.R : ℝ) * hiAbs) / 2 ^ 96 := div_le_div_of_nonneg_right hsq_diff hS.le
          _ = 4 * a.R * ((hiAbs : ℝ) / 2 ^ 96) := by ring
          _ ≤ 4 * K * a.R := by nlinarith only [hhi_K, Nat.cast_nonneg (α := ℝ) a.R]
      linarith
    have hfin := div_le_div_of_nonneg_right (hrad_real.trans hstep) hS.le
    have heq_rhs : (2 * K * (a.R : ℝ) + 3 / 2) / 2 ^ 96 =
        2 * K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
    rw [heq_rhs] at hfin
    linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 2 / 2 ^ 96 by norm_num]
  · rw [bsel_true, mk_rad_zero]
    positivity

theorem B_hull_rad_zero_ok_rad {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M) :
    (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmin : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = a.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMin
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hmax : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = b.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMax
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  refine ⟨rfl, ?_⟩
  unfold B.hull B.hullR
  rw [hmin, hmax, hsh]
  unfold B.fromShifted B.lbOf B.ubOf B.mid B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_eq_zero_of_le hle, nat_shr_eq, pow_one]
  have hm1 := Nat.div_mul_le_self (a.M + b.M) 2
  have hm2 := Nat.lt_div_mul_add (a := a.M + b.M) (b := 2) (by omega)
  have hr1 := Nat.div_mul_le_self (b.M - a.M) 2
  have hr2 := Nat.lt_div_mul_add (a := b.M - a.M) (b := 2) (by omega)
  set mQ := (a.M + b.M) / 2
  set rQ := (b.M - a.M) / 2
  have hm1R : (mQ : ℝ) * 2 ≤ (a.M : ℝ) + b.M := by exact_mod_cast hm1
  have hm2R : (a.M : ℝ) + b.M ≤ (mQ : ℝ) * 2 + 1 := by
    have : (a.M + b.M : ℕ) ≤ mQ * 2 + 1 := by omega
    exact_mod_cast this
  have hr1R : (rQ : ℝ) * 2 ≤ (b.M : ℝ) - a.M := by
    rw [← Nat.cast_sub hle]; exact_mod_cast hr1
  have hr2R : (b.M : ℝ) - a.M ≤ (rQ : ℝ) * 2 + 1 := by
    have : b.M - a.M ≤ rQ * 2 + 1 := by omega
    rw [← Nat.cast_sub hle]; exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have : ((rQ : ℝ) + 2) / 2 ^ 96 ≤ (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    linarith [show (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 =
      (((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96) / 2 + 2 / 2 ^ 96 by ring,
      show (2 : ℝ) / 2 ^ 96 ≤ 3 / 2 ^ 96 by norm_num]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : (a.M : ℝ) - 2 ^ 192 - 3 ≤ ((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2) := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((a.M : ℝ) - 2 ^ 192 - 3) / 2 ^ 96 =
      ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 - ((rQ : ℝ) + 2) / 2 ^ 96 by ring]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : ((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2) ≤ (b.M : ℝ) - 2 ^ 192 + 3 := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((b.M : ℝ) - 2 ^ 192 + 3) / 2 ^ 96 =
      ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 + 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 + ((rQ : ℝ) + 2) / 2 ^ 96 by ring]

/-! ### Bounds on `|expTail|`, `|erfTail|`, `expNeg32`, and `erfInt32` -/

private theorem erf_rat_bound_all (m1 : ℕ) (hm : 1 ≤ m1) :
    (2 * m1 - 1) * 3 ≤ 1 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 1 := ⟨m1 - 1, by omega⟩
  have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hsub]
  rcases j with _ | j
  · norm_num
  · nlinarith

private theorem erf_rat_bound_ge3 (m1 : ℕ) (hm : 3 ≤ m1) :
    (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 3 := ⟨m1 - 3, by omega⟩
  have hsub : 2 * (j + 3) - 1 = 2 * j + 5 := by omega
  rw [hsub]; nlinarith

theorem abs_expTail_le {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    ∀ k m : ℕ, |expTail u k m| ≤ 80 := by
  have hge4 : ∀ m k : ℕ, 4 ≤ k → |expTail u k m| ≤ 5 := by
    intro m
    induction m with
    | zero => intro k _; rw [expTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← expTail_step]
      have hk1 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk1
      have hprod : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
        have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 * (1 / 5) :=
          mul_le_mul hu4 hinv (by positivity) (by norm_num)
        have h2 := ih (k + 1) (by omega)
        nlinarith [abs_nonneg (expTail u (k + 1) m)]
      linarith [abs_one_sub_le (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)]
  have hk3 : ∀ m : ℕ, |expTail u 3 m| ≤ 6 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hge4 m 4 (by omega)
      have htri := abs_one_sub_le (u * ((3 : ℕ) + 1 : ℝ)⁻¹ * expTail u 4 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((3 : ℕ) : ℝ) + 1)⁻¹| = 1 / 4 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 4 m)]
  have hk2 : ∀ m : ℕ, |expTail u 2 m| ≤ 9 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk3 m
      have htri := abs_one_sub_le (u * ((2 : ℕ) + 1 : ℝ)⁻¹ * expTail u 3 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((2 : ℕ) : ℝ) + 1)⁻¹| = 1 / 3 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 3 m)]
  have hk1 : ∀ m : ℕ, |expTail u 1 m| ≤ 19 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk2 m
      have htri := abs_one_sub_le (u * ((1 : ℕ) + 1 : ℝ)⁻¹ * expTail u 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((1 : ℕ) : ℝ) + 1)⁻¹| = 1 / 2 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 2 m)]
  have hk0 : ∀ m : ℕ, |expTail u 0 m| ≤ 77 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk1 m
      have htri := abs_one_sub_le (u * ((0 : ℕ) + 1 : ℝ)⁻¹ * expTail u 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((0 : ℕ) : ℝ) + 1)⁻¹| = 1 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 1 m)]
  intro k m
  by_cases h4 : 4 ≤ k
  · exact (hge4 m k h4).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)
    · exact (hk2 m).trans (by norm_num)
    · exact (hk3 m).trans (by norm_num)

theorem abs_erfTail_le {w : ℝ} (hw0 : 0 ≤ w) (hw4 : w ≤ 4) :
    ∀ k m : ℕ, |erfTail w k m| ≤ 40 := by
  have hge2 : ∀ m k : ℕ, 2 ≤ k → |erfTail w k m| ≤ 21 := by
    intro m
    induction m with
    | zero => intro k _; rw [erfTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← erfTail_step]
      set m1 := k + 1
      have hrat : ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) ≤ 5 / 21 := by
        have hpos : (0 : ℝ) < (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 m1 (by omega)
      have hrat_nn : 0 ≤ ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
      have h2 := ih (k + 1) (by omega)
      have hprod : |w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k + 1) m| ≤ 20 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
        have h1 : w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) ≤ 4 * (5 / 21) :=
          mul_le_mul hw4 hrat hrat_nn (by norm_num)
        nlinarith [abs_nonneg (erfTail w (k + 1) m)]
      linarith [abs_one_sub_le (w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k + 1) m)]
  have hk1 : ∀ m : ℕ, |erfTail w 1 m| ≤ 27 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hge2 m 2 (by omega)
      have htri := abs_one_sub_le
        (w * (((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ)) * erfTail w 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ))| = 3 / 10 := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 2 m)]
  have hk0 : ∀ m : ℕ, |erfTail w 0 m| ≤ 37 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hk1 m
      have htri := abs_one_sub_le
        (w * (((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ)) * erfTail w 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ))| = 1 / 3 := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 1 m)]
  intro k m
  by_cases h2 : 2 ≤ k
  · exact (hge2 m k h2).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)

private theorem invIntB_ok_rad {k : ℕ} (hk : k < 31) :
    (invIntB k).ok = true ∧ (invIntB k).R = 3 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

private theorem erfRatioB_ok_rad {k : ℕ} (hk : k < 31) :
    (erfRatioB k).ok = true ∧ (erfRatioB k).R = 1 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

theorem expNeg32_ok_rad {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30) :
    (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96 := by
  have hu_in := (Bin_iff_Icc uB u).mp (hu hok)
  have hu0 : 0 ≤ u := hlb.trans hu_in.1
  have hu4 : u ≤ 4 := hu_in.2.trans hub
  have huB_rad_nn : 0 ≤ uB.rad := by unfold B.rad; positivity
  have huB_abs : |uB.mid| + uB.rad ≤ 5 := by
    have hlb' := hlb; have hub' := hub
    unfold B.lbOf at hlb'; unfold B.ubOf at hub'
    rw [abs_of_nonneg (by linarith)]; linarith
  let eps : ℝ := 5 * uB.rad + 20 / 2 ^ 96
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have heps_le : eps ≤ 1 / 2 ^ 26 := by dsimp only [eps]; norm_num at hrad ⊢; linarith
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (expTail u k m) →
      accB.rad ≤ (5 : ℝ) ^ (4 - min k 4) * (m : ℝ) * (100 * eps) →
      (expNegHorner uB k accB).ok = true ∧
      (expNegHorner uB k accB).rad ≤ 625 * 31 * (100 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [expNegHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (5 : ℝ) ^ (4 - min (k + 1) 4) ≤ 625 := by
          have : 4 - min (k + 1) 4 ≤ 4 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 625 * 31 * (100 * eps) := by
          calc accB.rad ≤ (5 : ℝ) ^ (4 - min (k + 1) 4) * (m : ℝ) * (100 * eps) := ha_rad
            _ ≤ 625 * 31 * (100 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        norm_num at heps_le ⊢; linarith
      rw [expNegHorner_succ]
      obtain ⟨hi_ok, hi_R⟩ := invIntB_ok_rad hk31
      have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_mem : Bmem (invIntB k) (((k : ℝ) + 1)⁻¹) := by
        rw [invIntB_eq]
        have hcast : ((Int.ofNat (k + 1) : Int) : ℝ) = (k : ℝ) + 1 := by
          change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1; push_cast; ring
        rw [← hcast]; exact Bmem_inv (Bmem_ofInt (Int.ofNat (k + 1)))
      have hinv_in : |((k : ℝ) + 1)⁻¹ - (invIntB k).mid| ≤ 3 / 2 ^ 96 := by
        have := hinv_mem hi_ok; unfold Bin B.rad at this; rwa [hi_R, Nat.cast_ofNat] at this
      have hinv_abs : |(invIntB k).mid| + (invIntB k).rad ≤ 2 := by
        have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        have htri := abs_le_abs_sub_add (invIntB k).mid (((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg h1] at htri
        have h396 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad huB_abs hinv_abs (by norm_num) (by norm_num)
      rw [hok, hi_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul uB (invIntB k)) (u * ((k : ℝ) + 1)⁻¹) := Bmem_mul hu hinv_mem
      have hp1_rad_eps : (B.mul uB (invIntB k)).rad ≤ eps := by
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        dsimp only [eps]; rw [hr] at hp1_rad; linarith
      let A : ℝ := if 4 ≤ k then 1 else 5
      have hA_bound : |(B.mul uB (invIntB k)).mid| + (B.mul uB (invIntB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul uB (invIntB k)).mid (u * ((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg (mul_nonneg hu0 (by positivity))] at htri
        have heps_10 : eps ≤ 1 / 20 := le_trans heps_le (by norm_num)
        dsimp only [A]; split_ifs with hk4
        · have hk5 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk4
          have hinv5 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk5
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 / 5 := by
            have := mul_le_mul hu4 hinv5 (by positivity) (by norm_num); linarith
          linarith
        · have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          linarith
      have hacc_val := abs_expTail_le hu0 hu4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 82 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (expTail u (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by dsimp only [A]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul uB (invIntB k)) accB)
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul uB (invIntB k)) accB).rad ≤ A * accB.rad + 100 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 8 * eps := by dsimp only [eps]; linarith [huB_rad_nn]
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 82)]
      have hp2_mid_le : |(B.mul (B.mul uB (invIntB k)) accB).mid| ≤ 400 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul uB (invIntB k)) accB).mid
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)
        have hval : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 320 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
          have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          nlinarith [abs_nonneg (expTail u (k + 1) m)]
        have hA5 : A ≤ 5 := by dsimp only [A]; split_ifs <;> norm_num
        have heps_small : 100 * eps ≤ 1 := by
          have : eps ≤ 1 / 100 := le_trans heps_le (by norm_num)
          linarith
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul uB (invIntB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)) (expTail u k (m + 1)) := by
        rw [← expTail_step]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)).rad ≤
          (5 : ℝ) ^ (4 - min k 4) * ((m + 1 : ℕ) : ℝ) * (100 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk4 : 4 ≤ k
        · have hm1 : 4 - min (k + 1) 4 = 0 := by omega
          have hm2 : 4 - min k 4 = 0 := by omega
          have hA1 : A = 1 := if_pos hk4
          rw [hm1, pow_zero, one_mul] at ha_rad
          rw [hm2, pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA5 : A = 5 := if_neg hk4
          rw [hA5] at hp2_rad_le
          interval_cases k
          · have c1 : (5 : ℝ) ^ (4 - min (0 + 1) 4) = 125 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (1 + 1) 4) = 25 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 1 4) = 125 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (2 + 1) 4) = 5 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 2 4) = 25 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (3 + 1) 4) = 1 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 3 4) = 5 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (expTail u 31 0) := by rw [expTail_zero_right]; exact Bmem_one
  obtain ⟨hp_ok, hp_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hnn_ok : B.nonneg uB = true := nonneg_of_zero_le hok hlb
  have hle4_ok : B.le uB B.four = true :=
    le_true_of_ubOf_le_lbOf hok B.four_exact.1 (hub.trans_eq B.four_exact.2.1.symm)
  unfold expNeg32; dsimp only []
  refine ⟨by rw [hnn_ok, hle4_ok, hp_ok]; rfl, ?_⟩
  unfold B.rad at hp_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  dsimp only [eps] at hp_rad
  unfold B.rad at hp_rad
  have h24 : (625 : ℝ) * 31 * (100 * (5 * ((uB.R : ℝ) / 2 ^ 96) + 20 / 2 ^ 96)) ≤
      2 ^ 24 * ((uB.R : ℝ) / 2 ^ 96) + 2 ^ 30 / 2 ^ 96 := by
    have hc1 : (625 : ℝ) * 31 * 500 ≤ 2 ^ 24 := by norm_num
    have hc2 : (625 : ℝ) * 31 * 2000 ≤ 2 ^ 30 := by norm_num
    have hR_nn : 0 ≤ (uB.R : ℝ) / 2 ^ 96 := by positivity
    nlinarith
  linarith

theorem erfInt32_ok_rad {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100) :
    (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51 := by
  have he_rad : eB.rad = 0 := by unfold B.rad; rw [hR]; simp
  have he_mem : Bmem eB eB.mid := Bmem_mid_of_rad_zero
  have hneq0 : B.exactEq eB B.zero = false := by
    cases heq : B.exactEq eB B.zero
    · rfl
    · exfalso; have := B.exactEq_sound heq he_mem Bmem_zero; linarith
  have hnn_ok : B.nonneg eB = true :=
    nonneg_of_zero_le hok (by unfold B.lbOf; rw [he_rad]; linarith)
  have hle2_ok : B.le eB B.two = true :=
    le_true_of_ubOf_le_lbOf hok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, he_rad]; linarith)
  obtain ⟨hw_ok, hw_rad⟩ := B_sq_ok_rad (a := eB) (K := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith)
  rw [hok] at hw_ok; rw [he_rad, mul_zero, zero_add] at hw_rad
  generalize hwB_def : B.sq eB = wB at hw_ok hw_rad
  generalize hw_def : eB.mid ^ 2 = w
  have hw0 : 0 ≤ w := by rw [← hw_def]; exact sq_nonneg _
  have hw4 : w ≤ 4 := by rw [← hw_def]; nlinarith
  have hw_mem : Bmem wB w := by rw [← hwB_def, ← hw_def]; exact Bmem_sq he_mem
  clear hw_def
  have hw_abs : |wB.mid| + wB.rad ≤ 5 := by
    have hin := hw_mem hw_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add wB.mid w
    rw [abs_of_nonneg hw0] at htri
    have h296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  generalize heps_def : ((20 : ℝ) / 2 ^ 96) = eps
  have heps_val : eps = 20 / 2 ^ 96 := heps_def.symm
  clear heps_def
  have heps_nn : 0 ≤ eps := by rw [heps_val]; positivity
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (erfTail w k m) →
      accB.rad ≤ (2 : ℝ) ^ (2 - min k 2) * (m : ℝ) * (60 * eps) →
      (erfIntHorner wB k accB).ok = true ∧
      (erfIntHorner wB k accB).rad ≤ 4 * 31 * (60 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [erfIntHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (2 : ℝ) ^ (2 - min (k + 1) 2) ≤ 4 := by
          have : 2 - min (k + 1) 2 ≤ 2 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 4 * 31 * (60 * eps) := by
          calc accB.rad ≤ (2 : ℝ) ^ (2 - min (k + 1) 2) * (m : ℝ) * (60 * eps) := ha_rad
            _ ≤ 4 * 31 * (60 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        have he1 : 4 * 31 * (60 * eps) ≤ 1 := by rw [heps_val]; norm_num
        exact h1.trans he1
      rw [erfIntHorner_succ]
      obtain ⟨hr_ok, hr_R⟩ := erfRatioB_ok_rad hk31
      generalize hrat_def :
        ((2 * (k + 1) - 1 : ℕ) : ℝ) / (((2 * (k + 1) + 1) * (k + 1) : ℕ) : ℝ) = rat
      have hrat_mem : Bmem (erfRatioB k) rat := by
        rw [← hrat_def, erfRatioB_eq]
        simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using
          Bmem_ofRat (Int.ofNat (2 * (k + 1) - 1)) ((2 * (k + 1) + 1) * (k + 1))
      have hrat_nn : 0 ≤ rat := by rw [← hrat_def]; positivity
      have hrat_le1 : rat ≤ 1 / 3 := by
        rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_all (k + 1) (by omega)
      have hrat_in : |rat - (erfRatioB k).mid| ≤ 1 / 2 ^ 96 := by
        have := hrat_mem hr_ok; unfold Bin B.rad at this; rwa [hr_R, Nat.cast_one] at this
      have hrat_abs : |(erfRatioB k).mid| + (erfRatioB k).rad ≤ 1 := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        have htri := abs_le_abs_sub_add (erfRatioB k).mid rat
        rw [abs_of_nonneg hrat_nn] at htri
        have h196 : (1 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad hw_abs hrat_abs (by norm_num) (by norm_num)
      rw [hw_ok, hr_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul wB (erfRatioB k)) (w * rat) := Bmem_mul hw_mem hrat_mem
      have hp1_rad_eps : (B.mul wB (erfRatioB k)).rad ≤ eps := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        rw [heps_val]; rw [hr] at hp1_rad; linarith
      generalize hA_def : (if 2 ≤ k then (1 : ℝ) else 2) = A
      have hA_bound : |(B.mul wB (erfRatioB k)).mid| + (B.mul wB (erfRatioB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul wB (erfRatioB k)).mid (w * rat)
        rw [abs_of_nonneg (mul_nonneg hw0 hrat_nn)] at htri
        have heps_small : eps ≤ 1 / 100 := by rw [heps_val]; norm_num
        rw [← hA_def]; split_ifs with hk2
        · have hrat2 : rat ≤ 5 / 21 := by
            rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
            exact_mod_cast erf_rat_bound_ge3 (k + 1) (by omega)
          have hwr : w * rat ≤ 20 / 21 := by
            have := mul_le_mul hw4 hrat2 hrat_nn (by norm_num); linarith
          linarith
        · have hwr : w * rat ≤ 4 / 3 := by
            have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
          linarith
      have hacc_val := abs_erfTail_le hw0 hw4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 42 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (erfTail w (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by rw [← hA_def]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul wB (erfRatioB k)) accB)
          (w * rat * erfTail w (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul wB (erfRatioB k)) accB).rad ≤ A * accB.rad + 60 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 18 * eps := by rw [heps_val]; norm_num
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 42)]
      have hp2_mid_le : |(B.mul (B.mul wB (erfRatioB k)) accB).mid| ≤ 100 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul wB (erfRatioB k)) accB).mid
          (w * rat * erfTail w (k + 1) m)
        have hwr : w * rat ≤ 4 / 3 := by
          have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
        have hval : |w * rat * erfTail w (k + 1) m| ≤ 80 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
          have := mul_le_mul hwr hacc_val (abs_nonneg _) (by norm_num)
          linarith
        have hA2 : A ≤ 2 := by rw [← hA_def]; split_ifs <;> norm_num
        have he60 : 60 * eps ≤ 1 := by rw [heps_val]; norm_num
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul wB (erfRatioB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)) (erfTail w k (m + 1)) := by
        rw [← erfTail_step, hrat_def]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)).rad ≤
          (2 : ℝ) ^ (2 - min k 2) * ((m + 1 : ℕ) : ℝ) * (60 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk2 : 2 ≤ k
        · have hm1' : 2 - min (k + 1) 2 = 0 := by omega
          have hm2' : 2 - min k 2 = 0 := by omega
          have hA1 : A = 1 := by rw [← hA_def]; exact if_pos hk2
          rw [hm1', pow_zero, one_mul] at ha_rad
          rw [hm2', pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA2 : A = 2 := by rw [← hA_def]; exact if_neg hk2
          rw [hA2] at hp2_rad_le
          interval_cases k
          · have c1 : (2 : ℝ) ^ (2 - min (0 + 1) 2) = 2 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (2 : ℝ) ^ (2 - min (1 + 1) 2) = 1 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 1 2) = 2 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (erfTail w 31 0) := by rw [erfTail_zero_right]; exact Bmem_one
  obtain ⟨hq_ok, hq_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hq_mem : Bmem (erfIntHorner wB 31 B.one) (erfTail w 0 31) :=
    Bmem_erfIntHorner hw_mem 31 0 h1_mem
  have hq_abs : |(erfIntHorner wB 31 B.one).mid| + (erfIntHorner wB 31 B.one).rad ≤ 42 := by
    have hin := hq_mem hq_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (erfIntHorner wB 31 B.one).mid (erfTail w 0 31)
    have hv := abs_erfTail_le hw0 hw4 0 31
    have hq1 : (erfIntHorner wB 31 B.one).rad ≤ 1 := by
      refine hq_rad.trans ?_; rw [heps_val]; norm_num
    linarith
  obtain ⟨hpoly_ok, hpoly_rad⟩ := B_mul_ok_rad (a := eB) (A := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith) hq_abs (by norm_num) (by norm_num)
  rw [hok, hq_ok] at hpoly_ok; simp only [band] at hpoly_ok
  rw [he_rad] at hpoly_rad
  unfold erfInt32; dsimp only []
  rw [hneq0, bsel_false, hwB_def]
  clear hwB_def
  refine ⟨by rw [hnn_ok, hle2_ok, hpoly_ok]; rfl, ?_⟩
  unfold B.rad at hpoly_rad hq_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  rw [heps_val] at hq_rad
  have hnum : (2 : ℝ) ^ 46 / 2 ^ 96 + (2 * (4 * 31 * (60 * (20 / 2 ^ 96))) + 4 / 2 ^ 96) ≤
      3 / 2 ^ 51 := by norm_num
  linarith

/-! ## 3. Fixed-Point 60-Bit Horner Loops `expNeg60Loop` and `erfQ60Loop` -/

theorem brecLoop_add {α : Type} (step : Nat → α → α) (a b : Nat) (acc : α) :
    brecLoop step (a + b) acc =
      brecLoop step a (brecLoop (fun k => step (a + k)) b acc) := by
  induction b generalizing acc with
  | zero => simp [brecLoop_zero]
  | succ b ih => rw [Nat.add_succ, brecLoop_succ, brecLoop_succ, ih]

private def exp60StepFn (u60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60))

private theorem expNeg60Loop_eq_brecLoop (u60 t acc : Nat) :
    expNeg60Loop u60 t acc = brecLoop (exp60StepFn u60) t acc := by
  have hf : expNeg60Loop._f u60 = brecLoop._f (exp60StepFn u60) := by
    funext x f a; cases x <;> rfl
  delta expNeg60Loop brecLoop; rw [hf]

private def erfQ60StepFn (w60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  let m := k + 1
  let num := 2 * m - 1
  let den := (2 * m + 1) * m
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60))

private theorem erfQ60Loop_eq_brecLoop (w60 t acc : Nat) :
    erfQ60Loop w60 t acc = brecLoop (erfQ60StepFn w60) t acc := by
  have hf : erfQ60Loop._f w60 = brecLoop._f (erfQ60StepFn w60) := by
    funext x f a; cases x <;> rfl
  delta erfQ60Loop brecLoop; rw [hf]

private theorem nat_fp60_step {num60 den acc : ℕ} (hden : 0 < den)
    (hbound : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) ≤ 1) :
    Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) ≤ 2 ^ 60 ∧
    |(Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) : ℝ) / 2 ^ 60 -
      (1 - ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 := by
  set out := Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60))
  have hs60 : Nat.shiftLeft 1 60 = 2 ^ 60 := by rw [nat_shl_eq, Nat.one_mul]
  have hd60 : Nat.shiftLeft den 60 = den * 2 ^ 60 := nat_shl_eq den 60
  have hd_pos : 0 < den * 2 ^ 60 := Nat.mul_pos hden (by positivity)
  have hdR_pos : (0 : ℝ) < (den : ℝ) * 2 ^ 60 := by
    have : ((den * 2 ^ 60 : ℕ) : ℝ) = (den : ℝ) * 2 ^ 60 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← this]; exact_mod_cast hd_pos
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  set q := (num60 * acc) / (den * 2 ^ 60)
  have hq1 := Nat.div_mul_le_self (num60 * acc) (den * 2 ^ 60)
  have hq2 := Nat.lt_div_mul_add (a := num60 * acc) (b := den * 2 ^ 60) hd_pos
  have hq1R : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (num60 : ℝ) * acc := by
    have hcast : ((q * (den * 2 ^ 60) : ℕ) : ℝ) ≤ ((num60 * acc : ℕ) : ℝ) := by exact_mod_cast hq1
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hcast
  have hq2R : (num60 : ℝ) * acc < ((q : ℝ) + 1) * ((den : ℝ) * 2 ^ 60) := by
    have hcast : ((num60 * acc : ℕ) : ℝ) < ((q * (den * 2 ^ 60) + den * 2 ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast hq2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hprod_le : (num60 : ℝ) * acc ≤ ((den : ℝ) * 2 ^ 60) * 2 ^ 60 := by
    have : ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) =
        ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by ring
    rw [← this, div_le_one (by positivity)] at hbound
    exact hbound
  have hq_le : q ≤ 2 ^ 60 := by
    have h1 : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (2 ^ 60 : ℝ) * ((den : ℝ) * 2 ^ 60) := by linarith
    have h2 : (q : ℝ) ≤ ((2 ^ 60 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact le_of_mul_le_mul_right h1 hdR_pos
    exact_mod_cast h2
  have hout_eq : out = 2 ^ 60 - q := by
    dsimp only [out, q]
    rw [hs60, hd60, Nat.mul_eq, nat_div_eq, Nat.sub_eq]
  refine ⟨by rw [hout_eq]; exact Nat.sub_le _ _, ?_⟩
  rw [hout_eq, Nat.cast_sub hq_le, Nat.cast_pow, Nat.cast_ofNat]
  have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) =
      ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by ring]
    rw [div_le_div_iff₀ hS60 (mul_pos hdR_pos hS60)]
    linarith
  have hq_div_ge : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 ≤
      (q : ℝ) / 2 ^ 60 := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 =
      (((num60 : ℝ) * acc) - (den : ℝ) * 2 ^ 60) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by field_simp]
    rw [div_le_div_iff₀ (mul_pos hdR_pos hS60) hS60]
    linarith
  rw [show ((2 : ℝ) ^ 60 - q) / 2 ^ 60 = 1 - (q : ℝ) / 2 ^ 60 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pow_div_factorial_anti {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : a ≤ m := hm
    refine le_trans ?_ ih
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ m + 1)
    have h1 : w / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (hw.trans hm1)
    have heq : (w ^ m * w) / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
        (w ^ m / (m.factorial : ℝ)) * (w / ((m : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_comm (m.factorial : ℝ)]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)

private theorem fp_horner_err_step {a' c a t E E' C : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ C)
    (hstep : |a' - (1 - c * a)| ≤ 1 / 2 ^ 60)
    (herr : |a - t| ≤ E)
    (hbound : 1 / 2 ^ 60 + C * E ≤ E') :
    |a' - (1 - c * t)| ≤ E' := by
  have hid : a' - (1 - c * t) = (a' - (1 - c * a)) + (-(c * (a - t))) := by ring
  rw [hid]
  have htri := abs_add_le (a' - (1 - c * a)) (-(c * (a - t)))
  rw [abs_neg, abs_mul, abs_of_nonneg hc0] at htri
  have hmul : c * |a - t| ≤ C * E := mul_le_mul hc herr (abs_nonneg _) (hc0.trans hc)
  linarith

private theorem fp_cond_of_tail_prod {c a t E P : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 4) (ht : c * t ≤ P) (herr : |a - t| ≤ E)
    (hPE : P + 4 * E ≤ 1) : c * a ≤ 1 := by
  have h1 : a ≤ t + E := by linarith [(abs_le.mp herr).2]
  have h2 : c * a ≤ c * (t + E) := mul_le_mul_of_nonneg_left h1 hc0
  have h3 : c * E ≤ 4 * E := mul_le_mul_of_nonneg_right hc (le_trans (abs_nonneg _) herr)
  linarith

theorem expNeg60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m0, rfl⟩ : ∃ m0, n = 3 + m0 := ⟨n - 3, by omega⟩
  have hm0 : 9 ≤ m0 := by omega
  rw [expNeg60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - expTail w (3 + j) m| ≤ 15 / 2 ^ 60 →
      brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        expTail w 3 (j + m)| ≤ 15 / 2 ^ 60 := by
    intro j
    induction j with
    | zero =>
      intro m acc hacc herr
      simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      have hk4 : (4 : ℝ) ≤ (3 + j : ℕ) + 1 := by
        have : 4 ≤ (3 + j) + 1 := by omega
        exact_mod_cast this
      have hr_eq : (w60 : ℝ) / (((3 + j + 1 : ℕ) : ℝ) * 2 ^ 60) =
          w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) := by
        rw [← hw_def, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
        ring
      have hr_le : w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 37 / 40 := by
        have h1 : (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 1 / 4 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk4
        calc w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ (37 / 10) * (1 / 4) :=
            mul_le_mul hw h1 (by positivity) (by norm_num)
          _ = 37 / 40 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step (num60 := w60) (den := 3 + j + 1) (acc := acc)
        (by omega) (by
          rw [hr_eq]
          calc (w * (((3 + j : ℕ) + 1 : ℝ)⁻¹)) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 40) * 1 := mul_le_mul hr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      have herr_next : |(exp60StepFn w60 (3 + j) acc : ℝ) / 2 ^ 60 - expTail w (3 + j) (m + 1)| ≤
          15 / 2 ^ 60 := by
        rw [← expTail_step]
        exact fp_horner_err_step (mul_nonneg hw0 (by positivity)) hr_le
          hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc3_le, hacc3_err⟩ := hhi m0 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, expTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc3_err
  generalize hacc3_def : brecLoop (fun k => exp60StepFn w60 (3 + k)) m0 s60 = acc3 at *
  -- Truncation bound on expPartSum (4 + m0) w = expTail w 0 (3 + m0):
  have hrem : |Real.exp (-w) - expTail w 0 (3 + m0)| ≤ 1 / 200 := by
    rw [expTail_zero_left]
    have h1 := abs_exp_neg_sub_expPartSum_le (3 + m0 + 1) hw0
    have h2 := pow_div_factorial_anti hw0 (by linarith) (a := 13) (b := 3 + m0 + 1)
      (by omega) (by omega)
    have h3 : w ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw 13) (by positivity)
    have h4 : (37 / 10 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ) ≤ 1 / 200 := by norm_num [Nat.factorial]
    exact h1.trans (h2.trans (h3.trans h4))
  have hexp_lb : (1 / 64 : ℝ) ≤ Real.exp (-w) := exp_neg_ge_of_le_37_10 hw
  have ht0_lb : 1 / 100 ≤ expTail w 0 (3 + m0) := by linarith [(abs_le.mp hrem).2]
  have ht0_step := expTail_step w 0 (2 + m0)
  have ht1_step := expTail_step w 1 (1 + m0)
  have ht2_step := expTail_step w 2 m0
  have hc0_inv : (((0 : ℕ) + 1 : ℝ)⁻¹) = 1 := by norm_num
  have hc1_inv : (((1 : ℕ) + 1 : ℝ)⁻¹) = 1 / 2 := by norm_num
  have hc2_inv : (((2 : ℕ) + 1 : ℝ)⁻¹) = 1 / 3 := by norm_num
  rw [hc0_inv, mul_one, show 0 + 1 = 1 by rfl, show 2 + m0 + 1 = 3 + m0 by omega] at ht0_step
  rw [hc1_inv, show 1 + 1 = 2 by rfl, show 1 + m0 + 1 = 2 + m0 by omega] at ht1_step
  rw [hc2_inv, show 2 + 1 = 3 by rfl, show m0 + 1 = 1 + m0 by omega] at ht2_step
  -- Step k = 2:
  have ha3_le1 : (acc3 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc3_le)
  have hk2_cond : ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc3 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha3_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_ub : expTail w 1 (2 + m0) ≤ 99 / 290 := by
        have h1 : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
      have ht2_lb : 13 / 37 ≤ expTail w 2 (1 + m0) := by
        have h1 : 65 / 100 ≤ w * (1 / 2) * expTail w 2 (1 + m0) := by linarith [ht1_step, ht1_ub]
        have hnn : 0 ≤ expTail w 2 (1 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
        nlinarith only [h1, hw, hnn]
      have ht3_prod : (w * (1 / 3)) * expTail w 3 m0 ≤ 24 / 37 := by linarith [ht2_step, ht2_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht3_prod hacc3_err (by norm_num)
  obtain ⟨hacc2_le, hacc2_step⟩ := nat_fp60_step (num60 := w60) (den := 3) (acc := acc3) (by omega) hk2_cond
  change exp60StepFn w60 2 acc3 ≤ 2 ^ 60 at hacc2_le
  change |(exp60StepFn w60 2 acc3 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc2_step
  generalize hacc2_def : exp60StepFn w60 2 acc3 = acc2 at *
  have hacc2_err : |(acc2 : ℝ) / 2 ^ 60 - expTail w 2 (1 + m0)| ≤ 20 / 2 ^ 60 := by
    rw [← ht2_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc2_step
    exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
      hacc2_step hacc3_err (by norm_num)
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc2_le)
  have hk1_cond : ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring]
    rcases le_total w (19 / 10) with hw19 | hw19
    · calc (w * (1 / 2)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (19 / 20) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hexp_ub : Real.exp (-w) ≤ 10 / 29 := by
        have h1 : (29 / 10 : ℝ) ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
        have hmul : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (-w)
        nlinarith only [h1, hmul, hpos]
      have ht0_ub : expTail w 0 (3 + m0) ≤ 36 / 100 := by linarith [(abs_le.mp hrem).1]
      have ht1_lb : 64 / 370 ≤ expTail w 1 (2 + m0) := by
        have h1 : 64 / 100 ≤ w * expTail w 1 (2 + m0) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ expTail w 1 (2 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw19, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (1 / 2)) * expTail w 2 (1 + m0) ≤ 306 / 370 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60) (den := 2) (acc := acc2) (by omega) hk1_cond
  change exp60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(exp60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : exp60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - expTail w 1 (2 + m0)| ≤ 38 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 37 / 20) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc1_le)
  have hk0_cond : ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring]
    rcases le_total w (9 / 10) with hw9 | hw9
    · calc w * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (9 / 10) * 1 := mul_le_mul hw9 ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_prod : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod hw0 (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨_, hacc0_step⟩ := nat_fp60_step (num60 := w60) (den := 1) (acc := acc1) (by omega) hk0_cond
  change |(exp60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h3_unroll : brecLoop (exp60StepFn w60) 3 acc3 = exp60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc2_def, hacc1_def]
  rw [h3_unroll, ← expTail_zero_left w (3 + m0), ← ht0_step]
  generalize exp60StepFn w60 0 acc1 = acc0 at hacc0_step ⊢
  rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step hw0 hw hacc0_step hacc1_err (by norm_num)

theorem erfQ60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m1, rfl⟩ : ∃ m1, n = 2 + m1 := ⟨n - 2, by omega⟩
  have hm1_ge : 10 ≤ m1 := by omega
  rw [erfQ60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) m| ≤ 10 / 2 ^ 60 →
      brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        erfTail w 2 (j + m)| ≤ 10 / 2 ^ 60 := by
    intro j
    induction j with
    | zero => intro m acc hacc herr; simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      set mk := 2 + j + 1
      let rat := ((2 * mk - 1 : ℕ) : ℝ) / (((2 * mk + 1) * mk : ℕ) : ℝ)
      have hrat_nn : 0 ≤ rat := by positivity
      have hrat_le : rat ≤ 5 / 21 := by
        dsimp only [rat]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 mk (by omega)
      have hr_eq : ((w60 * (2 * mk - 1) : ℕ) : ℝ) / ((((2 * mk + 1) * mk : ℕ) : ℝ) * 2 ^ 60) =
          w * rat := by
        rw [← hw_def]; dsimp only [rat]
        rw [Nat.cast_mul, div_eq_mul_inv, mul_inv]
        ring
      have hwr_le : w * rat ≤ 37 / 42 := by
        calc w * rat ≤ (37 / 10) * (5 / 21) := mul_le_mul hw hrat_le hrat_nn (by norm_num)
          _ = 37 / 42 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step
        (num60 := w60 * (2 * mk - 1)) (den := (2 * mk + 1) * mk) (acc := acc)
        (by positivity) (by
          rw [hr_eq]
          calc (w * rat) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 42) * 1 := mul_le_mul hwr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      change erfQ60StepFn w60 (2 + j) acc ≤ 2 ^ 60 at hstep_le
      change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hstep_err
      have herr_next : |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) (m + 1)| ≤
          10 / 2 ^ 60 := by
        rw [← erfTail_step]
        change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * erfTail w (2 + (j + 1)) m)| ≤ 10 / 2 ^ 60
        exact fp_horner_err_step (mul_nonneg hw0 hrat_nn) hwr_le hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc2_le, hacc2_err⟩ := hhi m1 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, erfTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc2_err
  generalize hacc2_def : brecLoop (fun k => erfQ60StepFn w60 (2 + k)) m1 s60 = acc2 at *
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew2 : ew ≤ 2 := by
    rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hrem : |erfInt_real_aux ew - ew * erfTail w 0 (2 + m1)| ≤ 1 / 40 := by
    rw [← hew_sq, erfTail_zero_left]
    have h1 := abs_erfInt_sub_erfPartSum_le (2 + m1 + 1) hew0 hew2
    have hle2 : ew * (4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ) ≤
        2 * ((4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hew2 (by positivity)
    have h2 := pow_div_factorial_anti (by norm_num) (le_rfl) (a := 13) (b := 2 + m1 + 1)
      (by omega) (by omega)
    have h3 : 2 * ((4 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ)) ≤ 1 / 40 := by norm_num [Nat.factorial]
    exact h1.trans (hle2.trans (by linarith))
  have ht0_step := erfTail_step w 0 (1 + m1)
  have ht1_step := erfTail_step w 1 m1
  dsimp only [] at ht0_step ht1_step
  have hr0 : ((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ) = 1 / 3 := by norm_num
  have hr1 : ((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ) = 3 / 10 := by norm_num
  rw [hr0, show 0 + 1 = 1 by rfl, show 1 + m1 + 1 = 2 + m1 by omega] at ht0_step
  rw [hr1, show 1 + 1 = 2 by rfl, show m1 + 1 = 1 + m1 by omega] at ht1_step
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc2_le)
  have hk1_cond : (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring]
    rcases le_total w (32 / 10) with hw32 | hw32
    · calc (w * (3 / 10)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (96 / 100) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 17 / 10 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_ub : erfInt_real_aux ew ≤ 9 / 10 :=
        (erfInt_strictMono.monotone hew2).trans erfInt_two_lt_nine_tenths.le
      have ht0_ub : erfTail w 0 (2 + m1) ≤ 37 / 68 := by
        have h1 : ew * erfTail w 0 (2 + m1) ≤ 37 / 40 := by linarith [(abs_le.mp hrem).1]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
      have ht1_lb : 27 / 74 ≤ erfTail w 1 (1 + m1) := by
        have h1 : 31 / 68 ≤ w * (1 / 3) * erfTail w 1 (1 + m1) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ erfTail w 1 (1 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw32, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (3 / 10)) * erfTail w 2 m1 ≤ 47 / 74 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60 * 3) (den := 10) (acc := acc2) (by omega) hk1_cond
  change erfQ60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(erfQ60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : erfQ60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - erfTail w 1 (1 + m1)| ≤ 13 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 111 / 100) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc1_le)
  have hk0_cond : (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 47 / 100 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_lb : 2 / 5 ≤ erfInt_real_aux ew :=
        (by norm_num : (2 / 5 : ℝ) ≤ 43 / 100).trans
          (erfInt_47_100_bounds.1.le.trans (erfInt_strictMono.monotone hew_ge))
      have ht0_lb : 3 / 16 ≤ erfTail w 0 (2 + m1) := by
        have h1 : 15 / 40 ≤ ew * erfTail w 0 (2 + m1) := by linarith [(abs_le.mp hrem).2]
        have hnn : 0 ≤ erfTail w 0 (2 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
        nlinarith only [h1, hew2, hnn]
      have ht1_prod : (w * (1 / 3)) * erfTail w 1 (1 + m1) ≤ 13 / 16 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨hacc0_le, hacc0_step⟩ := nat_fp60_step (num60 := w60 * 1) (den := 3) (acc := acc1) (by omega) hk0_cond
  change erfQ60StepFn w60 0 acc1 ≤ 2 ^ 60 at hacc0_le
  change |(erfQ60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h2_unroll : brecLoop (erfQ60StepFn w60) 2 acc2 = erfQ60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc1_def]
  rw [h2_unroll]
  generalize erfQ60StepFn w60 0 acc1 = acc0 at hacc0_le hacc0_step ⊢
  refine ⟨hacc0_le, ?_⟩
  rw [← ht0_step]
  rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
    hacc0_step hacc1_err (by norm_num)

/-! ## 4. Exact Newton Contraction & `newtonStep60` Error Analysis -/

noncomputable def exactNewton (eStar x : ℝ) : ℝ :=
  x + (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2))

noncomputable def polyQPrim (a u : ℝ) : ℝ :=
  (2 * a) * u ^ 2 +
  ((1 / 3 : ℝ) - 2 * a ^ 2) * u ^ 3 +
  ((-3 / 4 : ℝ) * a + a ^ 3) * u ^ 4 +
  ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a ^ 4) * u ^ 5 +
  ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3) * u ^ 6 +
  ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2) * u ^ 7 +
  ((-1 / 128 : ℝ) * a) * u ^ 8 +
  ((-1 / 2304 : ℝ)) * u ^ 9

private theorem hasDerivAt_polyQPrim (a u : ℝ) :
    HasDerivAt (polyQPrim a) (1 - (1 - a * u - u ^ 2 / 4) ^ 4) u := by
  unfold polyQPrim
  have p2 := (hasDerivAt_pow 2 u).const_mul (2 * a)
  have p3 := (hasDerivAt_pow 3 u).const_mul ((1 / 3 : ℝ) - 2 * a ^ 2)
  have p4 := (hasDerivAt_pow 4 u).const_mul ((-3 / 4 : ℝ) * a + a ^ 3)
  have p5 := (hasDerivAt_pow 5 u).const_mul ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a ^ 4)
  have p6 := (hasDerivAt_pow 6 u).const_mul ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3)
  have p7 := (hasDerivAt_pow 7 u).const_mul ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2)
  have p8 := (hasDerivAt_pow 8 u).const_mul ((-1 / 128 : ℝ) * a)
  have p9 := (hasDerivAt_pow 9 u).const_mul (-1 / 2304 : ℝ)
  exact (((((((p2.add p3).add p4).add p5).add p6).add p7).add p8).add p9).congr_deriv (by ring)

theorem exactNewton_le {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x) :
    exactNewton eStar x ≤ eStar := by
  let F : ℝ → ℝ := fun s => s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2)
  have hFx : F x = 0 := by simp [F]
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
    intro s
    have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
    refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
    rw [← Real.exp_add]; congr 2; ring
  have hF_nn : 0 ≤ F eStar := by
    rcases le_total x eStar with hle | hle
    · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hF_deriv s, by
          have : x ^ 2 - s ^ 2 ≤ 0 := by nlinarith only [hs.1, hx0]
          linarith [Real.exp_le_one_iff.mpr this]⟩)
      linarith [hFx]
    · let nF : ℝ → ℝ := fun s => -F s
      have hnF : ∀ s : ℝ, HasDerivAt nF (Real.exp (x ^ 2 - s ^ 2) - 1) s :=
        fun s => (hF_deriv s).neg.congr_deriv (by ring)
      have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hnF s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hnF s, by
          have : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
          linarith [Real.one_le_exp this]⟩)
      dsimp only [nF] at h; linarith [hFx]
  dsimp only [F] at hF_nn
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_left {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2) :
    eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2 := by
  let G : ℝ → ℝ := fun s => 2 * (s - x) ^ 2 -
    (s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2))
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (4 * (s - x) - (1 - Real.exp (x ^ 2 - s ^ 2))) s := by
    intro s
    have hq : HasDerivAt (fun z => 2 * (z - x) ^ 2) (4 * (s - x)) s :=
      (((hasDerivAt_id s).sub_const x).pow 2 |>.const_mul 2).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfInt_real_aux z - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact hq.sub hf
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hxe
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hexp : 1 + (x ^ 2 - s ^ 2) ≤ Real.exp (x ^ 2 - s ^ 2) := by
        linarith [Real.add_one_le_exp (x ^ 2 - s ^ 2)]
      have hsx : s ^ 2 - x ^ 2 ≤ 4 * (s - x) := by nlinarith only [hs.1, hs.2, he2]
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_right {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10) :
    eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2 := by
  let G : ℝ → ℝ := fun s =>
    (s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2)) - 4 * (x - s) ^ 2
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G ((1 - Real.exp (x ^ 2 - s ^ 2)) + 8 * (x - s)) s := by
    intro s
    have hq : HasDerivAt (fun z => 4 * (x - z) ^ 2) (-8 * (x - s)) s :=
      (((hasDerivAt_const s x).sub (hasDerivAt_id s)).pow 2 |>.const_mul 4).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfInt_real_aux z - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact (hf.sub hq).congr_deriv (by ring)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hex
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hv0 : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
      have hv4 : x ^ 2 - s ^ 2 ≤ 4 * (x - s) := by nlinarith only [hs.1, hs.2, he0, hx2]
      have hv_half : x ^ 2 - s ^ 2 ≤ 1 / 2 := by linarith [hs.1]
      have hexp := exp_le_one_add_two_mul hv0 hv_half
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_poly_left {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1) :
    eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D := by
  have hW0 : 0 ≤ W := hx0.trans hxW
  have ha_nn : 0 ≤ W / 2 := by linarith
  have hd0 : 0 ≤ eStar - x := sub_nonneg.mpr hxe
  let G : ℝ → ℝ := fun u => polyQPrim (W / 2) u -
    (u - (erfInt_real_aux (x + u) - erfInt_real_aux x) * Real.exp (x ^ 2))
  have hG0 : G 0 = 0 := by simp [G, polyQPrim]
  have hG_deriv : ∀ u : ℝ, HasDerivAt G
      ((1 - (1 - (W / 2) * u - u ^ 2 / 4) ^ 4) - (1 - Real.exp (x ^ 2 - (x + u) ^ 2))) u := by
    intro u
    have h1 := ((erfInt_hasDerivAt (x + u)).comp u ((hasDerivAt_id u).const_add x) |>.sub_const
      (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
    have hf : HasDerivAt (fun z => z - (erfInt_real_aux (x + z) - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - (x + u) ^ 2)) u := by
      refine ((hasDerivAt_id u).sub h1).congr_deriv ?_
      rw [mul_one, ← Real.exp_add]; congr 2; ring
    exact (hasDerivAt_polyQPrim (W / 2) u).sub hf
  have hGd := le_of_hasDerivAt_nonneg_off_finset ∅ hd0
    (fun u _ => (hG_deriv u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hG_deriv u, by
      have hu0 : 0 ≤ u := hu.1.le
      have huD : u ≤ D := hu.2.le.trans hd
      have hv_le : (x + u) ^ 2 - x ^ 2 ≤ 4 * ((W / 2) * u + u ^ 2 / 4) := by nlinarith
      have hbase_nn : 0 ≤ 1 - (W / 2) * u - u ^ 2 / 4 := by nlinarith
      have hexp1 : 1 - ((x + u) ^ 2 - x ^ 2) / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-((x + u) ^ 2 - x ^ 2) / 4)]
      have hbase_le : 1 - (W / 2) * u - u ^ 2 / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by linarith
      have hpow := pow_le_pow_left₀ hbase_nn hbase_le 4
      have hexp4 : (Real.exp (-((x + u) ^ 2 - x ^ 2) / 4)) ^ 4 = Real.exp (x ^ 2 - (x + u) ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith [hpow.trans_eq hexp4]⟩)
  have hmono := le_of_hasDerivAt_nonneg_off_finset ∅ hd
    (fun u _ => (hasDerivAt_polyQPrim (W / 2) u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hasDerivAt_polyQPrim (W / 2) u, by
      have hu0 : 0 ≤ u := hd0.trans hu.1.le
      have huD : u ≤ D := hu.2.le
      have hp_nn : 0 ≤ (W / 2) * u + u ^ 2 / 4 := by nlinarith
      have hp_le1 : (W / 2) * u + u ^ 2 / 4 ≤ 1 := by nlinarith
      have hpow : (1 - (W / 2) * u - u ^ 2 / 4) ^ 4 ≤ 1 ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith⟩)
  dsimp only [G] at hG0 hGd
  have hxd : x + (eStar - x) = eStar := by ring
  rw [hxd] at hGd
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_ge_43_100 {eStar x U : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hU_bound : x ≤ eStar + U) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10) :
    43 / 100 ≤ exactNewton eStar x := by
  rcases le_total x (47 / 100) with hx47 | hx47
  · have herf_x_le : erfInt_real_aux x ≤ erfInt_real_aux eStar :=
      erfInt_strictMono.monotone (hx47.trans he_lo)
    have herf47_le : erfInt_real_aux (47 / 100) ≤ erfInt_real_aux eStar :=
      erfInt_strictMono.monotone he_lo
    have hsub0 : erfInt_real_aux x ≤ x := by
      have h := sub_erfInt_mono hx0
      rw [erfInt_zero, sub_zero] at h
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    have hdiv_ge : erfInt_real_aux eStar - erfInt_real_aux x ≤
        (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      exact le_mul_of_one_le_right (by linarith) hexp_ge1
    unfold exactNewton
    linarith [erfInt_47_100_bounds.1]
  · rcases le_total x eStar with hxe | hex
    · unfold exactNewton
      have : 0 ≤ (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) :=
        div_nonneg (sub_nonneg.mpr (erfInt_strictMono.monotone hxe)) (Real.exp_pos _).le
      linarith
    · have h1 := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith

/-! ### `newtonStep60` Error & Step Contraction -/

set_option maxHeartbeats 400000 in
theorem newtonStep60_err {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50) :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  let tStar := erfInt_real_aux eStar
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hW_le : Wx ^ 2 ≤ 37 / 10 := by nlinarith only [hx_lo, hx_hi, hWx]
  unfold newtonStep60
  dsimp only []
  generalize hw60_def : Nat.shiftRight (Nat.mul x60 x60) 60 = w60
  let w := (w60 : ℝ) / 2 ^ 60
  have hw_bounds : 0 ≤ x ^ 2 - w ∧ x ^ 2 - w ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 x60) 60
    rw [hw60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hsq : x ^ 2 = ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) := by dsimp only [x]; ring
    dsimp only [w]
    constructor
    · rw [hsq, sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    · rw [hsq]
      have : ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) - (w60 : ℝ) / 2 ^ 60 =
          ((x60 : ℝ) * x60 - (w60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) := by ring
      rw [this, div_le_div_iff₀ (mul_pos hS60 hS60) hS60]; linarith
  clear hw60_def
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_Wx : w ≤ Wx ^ 2 := by
    have : x ^ 2 ≤ Wx ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
    linarith [hw_bounds.1]
  have hw_37 : w ≤ 37 / 10 := hw_Wx.trans hW_le
  -- Bound dfx60 / 2^60 vs exp(-x^2):
  have hexp_loop := expNeg60Loop_approx (w60 := w60) hn hw_37
  obtain ⟨hq_le, hq_loop⟩ := erfQ60Loop_approx (w60 := w60) hn hw_37
  generalize hdLoop_def : expNeg60Loop w60 n (Nat.shiftLeft 1 60) = dLoop at hexp_loop ⊢
  generalize hqLoop_def : erfQ60Loop w60 n (Nat.shiftLeft 1 60) = qLoop at hq_le hq_loop ⊢
  clear hdLoop_def hqLoop_def
  have hexp_trunc : |Real.exp (-w) - expPartSum (n + 1) w| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (abs_exp_neg_sub_expPartSum_le (n + 1) hw0).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw_Wx (n + 1)) (by positivity))
  have hexp_shift : |Real.exp (-w) - Real.exp (-(x ^ 2))| ≤ 1 / 2 ^ 60 := by
    have h1 : Real.exp (-(x ^ 2)) = Real.exp (-w) * Real.exp (-(x ^ 2 - w)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : 1 - (x ^ 2 - w) ≤ Real.exp (-(x ^ 2 - w)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 - w))]
    have h3 : Real.exp (-(x ^ 2 - w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw_bounds.1])
    have h4 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [h1]
    exact abs_le.mpr ⟨by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)],
      by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)]⟩
  have hrem_d_small : (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ 392 / 100000 := by
    have h1 := pow_div_factorial_anti (by positivity) (hW_le.trans (by norm_num))
      (a := 13) (b := n + 1) (by omega) (by omega)
    have h2 : (Wx ^ 2) ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hW_le 13) (by positivity)
    exact h1.trans (h2.trans (by norm_num [Nat.factorial]))
  have hexp_x_lb : (196 / 10000 : ℝ) ≤ Real.exp (-(x ^ 2)) := by
    have hx_sq : x ^ 2 ≤ 37 / 10 := (pow_le_pow_left₀ hx0 hx_hi 2).trans hW_le
    have h1 : 1 - x ^ 2 / 32 ≤ Real.exp (-(x ^ 2) / 32) := by
      linarith [Real.add_one_le_exp (-(x ^ 2) / 32)]
    have hpow := pow_le_pow_left₀ (by norm_num)
      ((by linarith : (283 / 320 : ℝ) ≤ 1 - x ^ 2 / 32).trans h1) 32
    have hexp : (Real.exp (-(x ^ 2) / 32)) ^ 32 = Real.exp (-(x ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact (by norm_num : (196 / 10000 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
  have hd_err_raw : |(dLoop : ℝ) / 2 ^ 60 - Real.exp (-(x ^ 2))| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
    have h1 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (expPartSum (n + 1) w) (Real.exp (-w))
    have h2 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (Real.exp (-w)) (Real.exp (-(x ^ 2)))
    rw [abs_sub_comm (Real.exp (-w))] at hexp_trunc
    have hexp_loop' : |(dLoop : ℝ) / 2 ^ 60 - expPartSum (n + 1) w| ≤ 150 / 2 ^ 60 := hexp_loop
    linarith
  have hd_lb : (1 / 64 : ℝ) ≤ (dLoop : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp hd_err_raw).1
    have hc : (152 : ℝ) / 2 ^ 60 ≤ 1 / 100000 := by norm_num
    linarith
  have hd_ge1 : 1 ≤ dLoop := by
    have hpos : (0 : ℝ) < (dLoop : ℝ) / 2 ^ 60 := lt_of_lt_of_le (by norm_num) hd_lb
    have hpos' : ((0 : ℕ) : ℝ) < dLoop := by
      rw [Nat.cast_zero]
      rcases le_or_gt (dLoop : ℝ) 0 with h | h
      · exfalso; linarith [div_nonpos_of_nonpos_of_nonneg h hS60.le]
      · exact h
    have : 0 < dLoop := (Nat.cast_lt (α := ℝ)).mp hpos'
    omega
  generalize hdfx60_def : B.natMax 1 dLoop = dfx60
  have hdfx_eq : dfx60 = dLoop := by
    rw [← hdfx60_def]
    unfold B.natMax
    cases hb : Nat.blt 1 dLoop
    · rw [bsel_false]
      have : dLoop ≤ 1 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  clear hdfx60_def
  -- Bound fx60 / 2^60 vs erfInt_real_aux x:
  generalize hfx60_def : Nat.shiftRight (Nat.mul x60 qLoop) 60 = fx60
  have hfx_shift : |(fx60 : ℝ) / 2 ^ 60 - x * ((qLoop : ℝ) / 2 ^ 60)| ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 qLoop) 60
    rw [hfx60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hp : x * ((qLoop : ℝ) / 2 ^ 60) = ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) := by
      dsimp only [x]; ring
    rw [hp]
    have hlo : 0 ≤ ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 := by
      rw [sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    have hhi : ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
      rw [show ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 =
        ((x60 : ℝ) * qLoop - (fx60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) by ring,
        div_le_div_iff₀ (mul_pos hS60 hS60) hS60]
      linarith
    exact abs_le.mpr ⟨by linarith only [hlo, hhi], by linarith only [hlo, hhi]⟩
  clear hfx60_def
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hew_le_x : ew ≤ x := by
    rw [← hew_def, ← Real.sqrt_sq hx0]; exact Real.sqrt_le_sqrt (by linarith [hw_bounds.1])
  clear hew_def
  have hx_sub_ew : x - ew ≤ 3 / 2 ^ 60 := by
    have hid : (x - ew) * (x + ew) = x ^ 2 - w := by rw [← hew_sq]; ring
    have hsum : 2 / 5 ≤ x + ew := by linarith
    have hprod_le : (x - ew) * (2 / 5) ≤ (x - ew) * (x + ew) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hew_le_x)
    linarith [hw_bounds.2, hid, hprod_le]
  have hq_loop' : |(qLoop : ℝ) / 2 ^ 60 - erfTail w 0 n| ≤ 20 / 2 ^ 60 := hq_loop
  have htail_abs : |erfTail w 0 n| ≤ 2 := by
    have hq_cast := (Nat.cast_le (α := ℝ)).mpr hq_le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hq_cast
    have hq1 : (qLoop : ℝ) / 2 ^ 60 ≤ 1 := (div_le_one hS60).mpr hq_cast
    have hq0 : 0 ≤ (qLoop : ℝ) / 2 ^ 60 := by positivity
    have h1 := (abs_le.mp hq_loop').1; have h2 := (abs_le.mp hq_loop').2
    have hc : (20 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    exact abs_le.mpr ⟨by linarith only [hq0, hq1, h1, h2, hc], by linarith only [hq0, hq1, h1, h2, hc]⟩
  have herf_ew_x : |erfInt_real_aux x - erfInt_real_aux ew| ≤ 3 / 2 ^ 60 := by
    let H : ℝ → ℝ := fun s => (s - ew) - (erfInt_real_aux s - erfInt_real_aux ew)
    have hHd : ∀ s : ℝ, HasDerivAt H (1 - Real.exp (-(s ^ 2))) s :=
      fun s => ((hasDerivAt_id s).sub_const ew).sub ((erfInt_hasDerivAt s).sub_const _)
    have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ hew_le_x
      (fun s _ => (hHd s).continuousAt.continuousWithinAt)
      (fun s _ _ => ⟨_, hHd s, by
        have hsq_np : -(s ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg s)
        linarith [Real.exp_le_one_iff.mpr hsq_np]⟩)
    dsimp only [H] at h1
    have h2 := erfInt_strictMono.monotone hew_le_x
    exact abs_le.mpr ⟨by linarith only [h1, h2, hx_sub_ew], by linarith only [h1, h2, hx_sub_ew]⟩
  have herf_trunc : |erfInt_real_aux ew - erfPartSum (n + 1) ew| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    let E : ℝ → ℝ := fun s => erfInt_real_aux s - erfPartSum (n + 1) s
    have hE0 : E 0 = 0 := by simp [E, erfInt_zero, erfPartSum]
    have hEd : ∀ s : ℝ, HasDerivAt E (Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)) s :=
      fun s => (erfInt_hasDerivAt s).sub (hasDerivAt_erfPartSum (n + 1) s)
    let C := (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hbnd : ∀ s ∈ Set.Ioo 0 ew, |Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)| ≤ C := by
      intro s hs
      have hs2 : s ^ 2 ≤ Wx ^ 2 := by
        have : s ^ 2 ≤ ew ^ 2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
        exact (hew_sq ▸ this).trans hw_Wx
      exact (abs_exp_neg_sub_expPartSum_le (n + 1) (sq_nonneg s)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hs2 (n + 1)) (by positivity))
    have hp := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).sub (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).sub (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).2]⟩)
    have hm := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).add (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).add (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).1]⟩)
    change C * 0 - E 0 ≤ C * ew - E ew at hp
    change C * 0 + E 0 ≤ C * ew + E ew at hm
    rw [hE0] at hp hm
    dsimp only [E] at hp hm
    have hCew : C * ew ≤ 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      dsimp only [C]
      calc (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * ew
          ≤ (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (hew_le_x.trans hx2) (by positivity)
        _ = 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
    exact abs_le.mpr ⟨by linarith only [hp, hm, hCew], by linarith only [hp, hm, hCew]⟩
  have hfx_err : |(fx60 : ℝ) / 2 ^ 60 - erfInt_real_aux x| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 178 / 2 ^ 60 := by
    have hew_tail : ew * erfTail w 0 n = erfPartSum (n + 1) ew := by
      rw [← hew_sq, erfTail_zero_left]
    have hx_q : |x * ((qLoop : ℝ) / 2 ^ 60) - x * erfTail w 0 n| ≤ 40 / 2 ^ 60 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul hx2 hq_loop' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hxe_tail : |x * erfTail w 0 n - ew * erfTail w 0 n| ≤ 6 / 2 ^ 60 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hew_le_x)]
      exact (mul_le_mul hx_sub_ew htail_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * ((qLoop : ℝ) / 2 ^ 60)) (x * erfTail w 0 n)
    have h2 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * erfTail w 0 n) (ew * erfTail w 0 n)
    have h3 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfPartSum (n + 1) ew) (erfInt_real_aux ew)
    have h4 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfInt_real_aux ew) (erfInt_real_aux x)
    rw [hew_tail] at h2 hxe_tail
    rw [abs_sub_comm (erfInt_real_aux ew)] at herf_trunc
    rw [abs_sub_comm (erfInt_real_aux x)] at herf_ew_x
    linarith only [hfx_shift, hx_q, hxe_tail, herf_trunc, herf_ew_x, h1, h2, h3, h4]
  -- Bound |exactNewton eStar x - x|:
  have hexact_le : exactNewton eStar x ≤ eStar := exactNewton_le (by linarith only [he_lo]) hx0
  have hexact_ge : eStar - max (2 * D ^ 2) (4 * U ^ 2) ≤ exactNewton eStar x := by
    rcases le_total x eStar with hxe | hex
    · have h1 := exactNewton_quad_left hx0 hxe (by linarith only [he_hi])
      have h2 : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith only [hxe]) (by linarith only [hD_bound]) 2
      linarith only [h1, h2, le_max_left (2 * D ^ 2) (4 * U ^ 2)]
    · have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only [hU_bound, hU_hi])
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith only [hU_bound]) 2
      linarith only [h1, h2, le_max_right (2 * D ^ 2) (4 * U ^ 2)]
  have hstep_abs : |(tStar - erfInt_real_aux x) / Real.exp (-(x ^ 2))| ≤ D + 2 * U := by
    have heq : (tStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) = exactNewton eStar x - x := by
      unfold exactNewton; ring
    rw [heq]
    rcases le_total x eStar with hxe | hex
    · have hge : x ≤ exactNewton eStar x := by
        unfold exactNewton
        have : 0 ≤ tStar - erfInt_real_aux x := sub_nonneg.mpr (erfInt_strictMono.monotone hxe)
        exact le_add_of_nonneg_right (div_nonneg this (Real.exp_pos _).le)
      exact abs_le.mpr ⟨by linarith only [hge, hD0, hU0], by linarith only [hexact_le, hD_bound, hU0]⟩
    · have h4U : 4 * U ^ 2 ≤ U := by nlinarith only [hU0, hU_hi]
      have hmax_le : eStar - x - U ≤ exactNewton eStar x - x := by
        have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only [hU_bound, hU_hi])
        have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith only [hU_bound]) 2
        linarith only [h1, h2, h4U]
      exact abs_le.mpr ⟨by linarith only [hmax_le, hU_bound, hD0], by linarith only [hexact_le, hex, hD0, hU0]⟩
  -- Perturbation of quotient ((t60 - fx60) / dfx60):
  let numApprox := ((t60 : ℝ) - fx60) / 2 ^ 60
  let numExact := tStar - erfInt_real_aux x
  let denApprox := (dfx60 : ℝ) / 2 ^ 60
  let denExact := Real.exp (-(x ^ 2))
  have hden_pos : 0 < denApprox := by dsimp only [denApprox]; rw [hdfx_eq]; linarith only [hd_lb]
  have hnum_err : |numApprox - numExact| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 := by
    have hid : numApprox - numExact =
        ((t60 : ℝ) / 2 ^ 60 - tStar) - ((fx60 : ℝ) / 2 ^ 60 - erfInt_real_aux x) := by
      dsimp only [numApprox, numExact]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by dsimp only [tStar]; linarith only [ht_err, hfx_err])
  have hquot_err : |numApprox / denApprox - numExact / denExact| ≤ P - 2 / 2 ^ 60 := by
    have hid : numApprox / denApprox - numExact / denExact =
        (numApprox - numExact) / denApprox +
        (numExact / denExact) * ((denExact - denApprox) / denApprox) := by
      have hd1 : denApprox ≠ 0 := hden_pos.ne'
      have hd2 : denExact ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hd1, hd2]; ring
    rw [hid]
    have htri := abs_add_le ((numApprox - numExact) / denApprox)
      ((numExact / denExact) * ((denExact - denApprox) / denApprox))
    rw [abs_div (numApprox - numExact) denApprox, abs_mul,
      abs_div (denExact - denApprox) denApprox, abs_of_pos hden_pos] at htri
    have hinv64 : (denApprox)⁻¹ ≤ 64 := by
      have h1 : (1 / 64 : ℝ) ≤ denApprox := by dsimp only [denApprox]; rwa [hdfx_eq]
      rw [inv_eq_one_div]; exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
    have ht1 : |numApprox - numExact| / denApprox ≤
        64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul hinv64 hnum_err (abs_nonneg _) (by norm_num)
    have hden_err : |denExact - denApprox| ≤
        (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
      dsimp only [denApprox, denExact]; rw [hdfx_eq, abs_sub_comm]; exact hd_err_raw
    have ht2 : |numExact / denExact| * (|denExact - denApprox| / denApprox) ≤
        64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by
      have hd_div : |denExact - denApprox| / denApprox ≤
          64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul hinv64 hden_err (abs_nonneg _) (by norm_num)
      calc |numExact / denExact| * (|denExact - denApprox| / denApprox)
          ≤ (D + 2 * U) * (64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) :=
            mul_le_mul hstep_abs hd_div (by positivity) (by linarith only [hD0, hU0])
        _ = 64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by ring
    linarith only [htri, ht1, ht2, hP]
  -- Relate raw / 2^60 to x + numApprox / denApprox:
  have hdfx_pos : 0 < dfx60 := by rw [hdfx_eq]; omega
  generalize htwo60_def : Nat.shiftLeft 2 60 = two60
  generalize hraw_def :
    bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60)) = raw
  have hraw_err : |(raw : ℝ) / 2 ^ 60 - (x + numApprox / denApprox)| ≤ 1 / 2 ^ 60 := by
    rw [← hraw_def]
    have hdr : (0 : ℝ) < dfx60 := by
      have := (Nat.cast_lt (α := ℝ)).mpr hdfx_pos
      rwa [Nat.cast_zero] at this
    cases hblt : Nat.blt t60 fx60
    · rw [bsel_false]
      have hle_tf : fx60 ≤ t60 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (t60 - fx60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (t60 - fx60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (t60 - fx60) 60 : ℕ) : ℝ) = ((t60 : ℝ) - fx60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hle_tf, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = ((t60 : ℝ) - fx60) / dfx60 := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']
      rw [Nat.cast_add, show ((x60 : ℝ) + q) / 2 ^ 60 - (x + numApprox / denApprox) =
        (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 by rw [hnd]; dsimp only [x]; ring]
      have hlo : -(1 / 2 ^ 60) ≤ (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 := by
        have h1 : ((t60 : ℝ) - fx60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      have hhi : (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      exact abs_le.mpr ⟨hlo, by linarith only [hhi]⟩
    · rw [bsel_true]
      have hlt_tf : t60 < fx60 := Eq.mp Nat.blt_eq hblt
      simp only [Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (fx60 - t60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (fx60 - t60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (fx60 - t60) 60 : ℕ) : ℝ) = ((fx60 : ℝ) - t60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hlt_tf.le, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = -(((fx60 : ℝ) - t60) / dfx60) := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']; ring
      have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((fx60 : ℝ) - t60) / dfx60 := by
        rw [div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
      have hne_eq : numExact / denExact = exactNewton eStar x - x := by
        dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
      have hq_le_x60 : q ≤ x60 := by
        have h1 := (abs_le.mp hquot_err).1
        rw [hnd, hne_eq] at h1
        have hlt_x : (q : ℝ) / 2 ^ 60 < (x60 : ℝ) / 2 ^ 60 := by
          have hx_def : x = (x60 : ℝ) / 2 ^ 60 := rfl
          have hc : (0 : ℝ) ≤ 2 / 2 ^ 60 := by positivity
          linarith only [hq_div_le, h1, hexact_ge43, hP_small, hx_def, hc]
        have hlt_nat : (q : ℝ) < x60 := (div_lt_div_iff_of_pos_right hS60).mp hlt_x
        exact ((Nat.cast_lt (α := ℝ)).mp hlt_nat).le
      rw [Nat.cast_sub hq_le_x60]
      rw [show ((x60 : ℝ) - q) / 2 ^ 60 - (x + numApprox / denApprox) =
        ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 by rw [hnd]; dsimp only [x]; ring]
      have hhi : ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
        have h1 : ((fx60 : ℝ) - t60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      exact abs_le.mpr ⟨by linarith only [hq_div_le], hhi⟩
  clear hraw_def
  have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
  have hne_eq : x + numExact / denExact = exactNewton eStar x := by
    dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
  have hraw_exact : |(raw : ℝ) / 2 ^ 60 - exactNewton eStar x| ≤ P - 1 / 2 ^ 60 := by
    have htri := abs_sub_le ((raw : ℝ) / 2 ^ 60) (x + numApprox / denApprox) (x + numExact / denExact)
    have hsub : (x + numApprox / denApprox) - (x + numExact / denExact) =
        numApprox / denApprox - numExact / denExact := by ring
    rw [hsub, hne_eq] at htri
    linarith only [htri, hraw_err, hquot_err]
  have hraw_le_two60 : raw ≤ two60 := by
    have hub : (raw : ℝ) / 2 ^ 60 < 2 := by
      have h1 := (abs_le.mp hraw_exact).2
      have hc : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
      linarith only [h1, hexact_le, he_hi, hP_small, hc]
    have ht : (two60 : ℝ) = 2 * 2 ^ 60 := by
      rw [← htwo60_def, nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlt_R : (raw : ℝ) < two60 := by rw [ht]; linarith [(div_lt_iff₀ hS60).mp hub]
    exact ((Nat.cast_lt (α := ℝ)).mp hlt_R).le
  clear htwo60_def
  have hmin_raw : B.natMin two60 raw = raw := by
    unfold B.natMin
    cases hb : Nat.blt two60 raw
    · rfl
    · have : two60 < raw := Eq.mp Nat.blt_eq hb; omega
  rw [hmin_raw]
  have hc_pos : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
  refine ⟨?_, hraw_exact.trans (by linarith only [hc_pos])⟩
  have hlo := (abs_le.mp hraw_exact).1
  linarith only [hlo, hexact_ge43, hP_small, hc_pos]

private theorem newtonStep60_contract_split {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · rcases le_total (eStar - x) D_split with hds | hds
    · have hp := exactNewton_poly_left hx0 hx_hi hxe hds hWD1
      linarith
    · have hx_sub : x ≤ 191 / 100 - D_split := by linarith
      have hp := exactNewton_poly_left hx0 hx_sub hxe (by linarith) hWD2
      linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

private theorem newtonStep60_contract_quad {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · have hp := exactNewton_quad_left hx0 hxe (by linarith)
    have hsq : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

/-! ## 5. 8-Step Accuracy of `newtonErfGuess96` & `YValLeft_ok_invV_near_collar` -/

theorem newtonErfGuess96_acc {tB : B} {eStar : ℝ}
    (htB_R : tB.R = 0)
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (htStar_lo : 442 / 1000 ≤ erfInt_real_aux eStar)
    (htStar_hi : erfInt_real_aux eStar ≤ 8794 / 10000)
    (htB_err : |tB.mid - erfInt_real_aux eStar| ≤ 1 / 2 ^ 64) :
    |(newtonErfGuess96 tB : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have htB_mid_lo : 441 / 1000 ≤ tB.mid := by
    have h1 := (abs_le.mp htB_err).1
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have htB_mid_hi : tB.mid ≤ 881 / 1000 := by
    have h1 := (abs_le.mp htB_err).2
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have hcO_le : B.cO ≤ tB.M := by
    have h1 : 0 ≤ ((tB.M : ℝ) - 2 ^ 192) / 2 ^ 96 := by unfold B.mid at htB_mid_lo; linarith
    have h2 : (B.cO : ℝ) ≤ tB.M := by
      rw [cO_eq]; linarith [(le_div_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hloNat_mid : (B.loNat tB : ℝ) / 2 ^ 96 = tB.mid := by
    unfold B.loNat B.mid
    rw [htB_R, Nat.add_eq, Nat.add_zero, Nat.sub_eq, Nat.cast_sub hcO_le, cO_eq]
  unfold newtonErfGuess96
  dsimp only []
  generalize hq60_def : Nat.shiftRight (B.loNat tB) 36 = q60
  have hq60_approx : 0 ≤ tB.mid - (q60 : ℝ) / 2 ^ 60 ∧ tB.mid - (q60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (B.loNat tB) 36
    rw [hq60_def] at h1R h2R
    rw [← hloNat_mid, show (2 : ℝ) ^ 96 = 2 ^ 36 * 2 ^ 60 by norm_num]
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ hS60 (by positivity)]; linarith
    · rw [show (B.loNat tB : ℝ) / (2 ^ 36 * 2 ^ 60) - (q60 : ℝ) / 2 ^ 60 =
        ((B.loNat tB : ℝ) - (q60 : ℝ) * 2 ^ 36) / (2 ^ 36 * 2 ^ 60) by ring,
        div_le_div_iff₀ (by positivity) hS60]
      linarith
  clear hq60_def
  have hq60_lt_two60 : q60 ≤ Nat.shiftLeft 2 60 := by
    have h1 : (q60 : ℝ) / 2 ^ 60 < 2 := by linarith [hq60_approx.1]
    have h2 : ((Nat.shiftLeft 2 60 : ℕ) : ℝ) = 2 * 2 ^ 60 := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : (q60 : ℝ) < Nat.shiftLeft 2 60 := by rw [h2]; linarith [(div_lt_iff₀ hS60).mp h1]
    exact ((Nat.cast_lt (α := ℝ)).mp h3).le
  generalize ht60_def : B.natMin (Nat.shiftLeft 2 60) q60 = t60
  have ht60_eq : t60 = q60 := by
    rw [← ht60_def]
    unfold B.natMin
    cases hb : Nat.blt (Nat.shiftLeft 2 60) q60
    · rfl
    · have : Nat.shiftLeft 2 60 < q60 := Eq.mp Nat.blt_eq hb; omega
  clear ht60_def
  have ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60 := by
    rw [ht60_eq]
    have h1 := abs_sub_le ((q60 : ℝ) / 2 ^ 60) tB.mid (erfInt_real_aux eStar)
    have h2 : |(q60 : ℝ) / 2 ^ 60 - tB.mid| ≤ 1 / 2 ^ 60 :=
      abs_le.mpr ⟨by linarith [hq60_approx.2], by linarith [hq60_approx.1]⟩
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  -- Initial iterate x0 = t60 / 2^60 bounds:
  have hx0_lo : 2 / 5 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_hi : (t60 : ℝ) / 2 ^ 60 ≤ 89 / 100 := by
    have h1 := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_U : (t60 : ℝ) / 2 ^ 60 ≤ eStar + 0 := by
    have hsub := sub_erfInt_mono he_lo
    have h47 := erfInt_47_100_bounds.2
    have herr := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_D : eStar - 104 / 100 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have hsub := sub_erfInt_mono he_hi
    have h191 := erfInt_191_100_gt
    have herr := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
    linarith
  -- Step 1: n = 12, Wx = 89/100, D = 104/100, U = 0, Ds = 104/100 -> D1 = 70/100, U1 = 1/10^6
  have hstep1 := newtonStep60_contract_split
    (t60 := t60) (x60 := t60) (n := 12)
    (Wx := 89 / 100) (D := 104 / 100) (U := 0) (P := 1 / 10 ^ 6)
    (D_split := 104 / 100) (D' := 70 / 100)
    he_lo he_hi ht_err (by omega) hx0_lo hx0_hi (by norm_num) hx0_D hx0_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx1_def : newtonStep60 t60 t60 12 = x1 at hstep1 ⊢
  clear hx1_def
  obtain ⟨hx1_lo, hx1_D, hx1_U, hx1_err⟩ := hstep1
  have hx1_Wx : (x1 : ℝ) / 2 ^ 60 ≤ 29 / 20 := by
    let x0 := (t60 : ℝ) / 2 ^ 60
    have hx0_le_e : x0 ≤ eStar := by dsimp only [x0]; linarith
    have hnum_ub : erfInt_real_aux eStar - erfInt_real_aux x0 ≤ 21 / 100 := by
      have hsub := sub_erfInt_mono hx0_hi
      have h89 := erfInt_89_100_gt
      have herr := (abs_le.mp ht_err).1
      have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 100 := by norm_num
      dsimp only [x0]; linarith
    have hden_lb : (2 / 5 : ℝ) ≤ Real.exp (-(x0 ^ 2)) := by
      have hx0_sq : x0 ^ 2 ≤ 4 / 5 := by dsimp only [x0]; nlinarith [hx0_lo, hx0_hi]
      have h1 : 1 - x0 ^ 2 / 4 ≤ Real.exp (-(x0 ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-(x0 ^ 2) / 4)]
      have hpow := pow_le_pow_left₀ (by norm_num) ((by linarith : (4 / 5 : ℝ) ≤ 1 - x0 ^ 2 / 4).trans h1) 4
      have hexp : (Real.exp (-(x0 ^ 2) / 4)) ^ 4 = Real.exp (-(x0 ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact (by norm_num : (2 / 5 : ℝ) ≤ (4 / 5 : ℝ) ^ 4).trans (hpow.trans_eq hexp)
    have hex_ub : exactNewton eStar x0 ≤ 283 / 200 := by
      unfold exactNewton
      have hdiv : (erfInt_real_aux eStar - erfInt_real_aux x0) / Real.exp (-(x0 ^ 2)) ≤
          (21 / 100) / (2 / 5) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        nlinarith [Real.exp_pos (-(x0 ^ 2))]
      dsimp only [x0] at hdiv ⊢; linarith [hx0_hi]
    have herr1 := (abs_le.mp hx1_err).2
    have hc : (1 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    dsimp only [x0] at hex_ub
    linarith
  -- Step 2: n = 12, Wx = 29/20, D = 70/100, U = 1/10^6, Ds = 55/100 -> D2 = 45/100, U2 = 1/1000
  have hstep2 := newtonStep60_contract_split
    (t60 := t60) (x60 := x1) (n := 12)
    (Wx := 29 / 20) (D := 70 / 100) (U := 1 / 10 ^ 6) (P := 1 / 1000)
    (D_split := 55 / 100) (D' := 45 / 100)
    he_lo he_hi ht_err (by omega) hx1_lo hx1_Wx (by norm_num) hx1_D hx1_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx2_def : newtonStep60 t60 x1 12 = x2 at hstep2 ⊢
  clear hx2_def
  obtain ⟨hx2_lo, hx2_D, hx2_U, _⟩ := hstep2
  -- Step 3: n = 16, Wx = 192/100, D = 45/100, U = 1/1000, Ds = 35/100 -> D3 = 24/100, U3 = 21/10000
  have hstep3 := newtonStep60_contract_split
    (t60 := t60) (x60 := x2) (n := 16)
    (Wx := 192 / 100) (D := 45 / 100) (U := 1 / 1000) (P := 21 / 10000)
    (D_split := 35 / 100) (D' := 24 / 100)
    he_lo he_hi ht_err (by omega) hx2_lo (by linarith) (le_rfl) hx2_D hx2_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx3_def : newtonStep60 t60 x2 16 = x3 at hstep3 ⊢
  clear hx3_def
  obtain ⟨hx3_lo, hx3_D, hx3_U, _⟩ := hstep3
  -- Step 4: n = 20, Wx = 192/100, D = 24/100, U = 21/10000, Ds = 19/100 -> D4 = 84/1000, U4 = 3/10^6
  have hstep4 := newtonStep60_contract_split
    (t60 := t60) (x60 := x3) (n := 20)
    (Wx := 192 / 100) (D := 24 / 100) (U := 21 / 10000) (P := 3 / 10 ^ 6)
    (D_split := 19 / 100) (D' := 84 / 1000)
    he_lo he_hi ht_err (by omega) hx3_lo (by linarith) (le_rfl) hx3_D hx3_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx4_def : newtonStep60 t60 x3 20 = x4 at hstep4 ⊢
  clear hx4_def
  obtain ⟨hx4_lo, hx4_D, hx4_U, _⟩ := hstep4
  have hx4_Wx : (x4 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (3 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 5: n = 24, Wx = 192/100, D = 84/1000, U = 3/10^6, Ds = 70/1000 -> D5 = 122/10000, U5 = 2/10^9
  have hstep5 := newtonStep60_contract_split
    (t60 := t60) (x60 := x4) (n := 24)
    (Wx := 192 / 100) (D := 84 / 1000) (U := 3 / 10 ^ 6) (P := 2 / 10 ^ 9)
    (D_split := 70 / 1000) (D' := 122 / 10000)
    he_lo he_hi ht_err (by omega) hx4_lo hx4_Wx (le_rfl) hx4_D hx4_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx5_def : newtonStep60 t60 x4 24 = x5 at hstep5 ⊢
  clear hx5_def
  obtain ⟨hx5_lo, hx5_D, hx5_U, _⟩ := hstep5
  have hx5_Wx : (x5 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 9 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 6: n = 28, Wx = 192/100, D = 122/10000, U = 2/10^9 -> D6 = 30/100000, U6 = 5/10^13
  have hstep6 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x5) (n := 28)
    (Wx := 192 / 100) (D := 122 / 10000) (U := 2 / 10 ^ 9) (P := 5 / 10 ^ 13) (D' := 30 / 100000)
    he_lo he_hi ht_err (by omega) hx5_lo hx5_Wx (le_rfl) hx5_D hx5_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx6_def : newtonStep60 t60 x5 28 = x6 at hstep6 ⊢
  clear hx6_def
  obtain ⟨hx6_lo, hx6_D, hx6_U, _⟩ := hstep6
  have hx6_Wx : (x6 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (5 : ℝ) / 10 ^ 13 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 7: n = 30, Wx = 192/100, D = 30/100000, U = 5/10^13 -> D7 = 181/10^9, U7 = 2/10^14
  have hstep7 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x6) (n := 30)
    (Wx := 192 / 100) (D := 30 / 100000) (U := 5 / 10 ^ 13) (P := 2 / 10 ^ 14) (D' := 181 / 10 ^ 9)
    he_lo he_hi ht_err (by omega) hx6_lo hx6_Wx (le_rfl) hx6_D hx6_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx7_def : newtonStep60 t60 x6 30 = x7 at hstep7 ⊢
  clear hx7_def
  obtain ⟨hx7_lo, hx7_D, hx7_U, _⟩ := hstep7
  have hx7_Wx : (x7 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 14 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 8: n = 31, Wx = 192/100, D = 181/10^9, U = 2/10^14 -> D8 = 3/2^45, P8 = 11/10^15
  have hstep8 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x7) (n := 31)
    (Wx := 192 / 100) (D := 181 / 10 ^ 9) (U := 2 / 10 ^ 14) (P := 11 / 10 ^ 15) (D' := 3 / 2 ^ 45)
    he_lo he_hi ht_err (by omega) hx7_lo hx7_Wx (le_rfl) hx7_D hx7_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx8_def : newtonStep60 t60 x7 31 = x8 at hstep8 ⊢
  clear hx8_def
  obtain ⟨_, hx8_D, hx8_U, _⟩ := hstep8
  have hsh8 : ((Nat.shiftLeft x8 36 : ℕ) : ℝ) / 2 ^ 96 = (x8 : ℝ) / 2 ^ 60 := by
    rw [nat_shl_eq, Nat.cast_mul]; push_cast; ring
  rw [hsh8]
  have hc8 : (11 : ℝ) / 10 ^ 15 ≤ 3 / 2 ^ 45 := by norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def halfSqrtPiB : B := B.div B.fastSqrtPi B.two

private theorem halfSqrtPiB_props :
    halfSqrtPiB.ok = true ∧
    Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true ∧
    B.le B.zero halfSqrtPiB = true ∧
    B.le halfSqrtPiB B.one = true := by
  decide +kernel

private theorem erfInt_diff_ge_div_52 {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 192 / 100) :
    (b - a) / 52 ≤ erfInt_real_aux b - erfInt_real_aux a := by
  let g : ℝ → ℝ := fun s => erfInt_real_aux s - s / 52
  have hg : ∀ s : ℝ, HasDerivAt g (Real.exp (-(s ^ 2)) - 1 / 52) s :=
    fun s => (erfInt_hasDerivAt s).sub ((hasDerivAt_id s).div_const 52)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hg s, by
      have hs_sq : s ^ 2 ≤ 37 / 10 := by nlinarith [ha, hs.1, hs.2, hb]
      have h1 : 1 - s ^ 2 / 32 ≤ Real.exp (-(s ^ 2) / 32) := by
        linarith [Real.add_one_le_exp (-(s ^ 2) / 32)]
      have hpow := pow_le_pow_left₀ (by norm_num)
        ((by linarith : (283 / 320 : ℝ) ≤ 1 - s ^ 2 / 32).trans h1) 32
      have hexp : (Real.exp (-(s ^ 2) / 32)) ^ 32 = Real.exp (-(s ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hlb := (by norm_num : (1 / 52 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
      linarith⟩)
  dsimp only [g] at hle
  linarith

theorem B_max_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.max a b).ok = band a.ok b.ok ∧
    (B.max a b).R = 2 ∧
    (B.max a b).mid = max a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMax (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.max B.maxR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMax a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMax
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, max_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, max_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]

theorem B_min_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.min a b).ok = band a.ok b.ok ∧
    (B.min a b).R = 2 ∧
    (B.min a b).mid = min a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMin (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.min B.minR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMin a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMin
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]

private theorem erfcinv2cStep_eq_narrow {T : B} {g1 g2 pad mLo mHi : ℕ} {eLo eHi : B}
    (hT_ok : T.ok = true)
    (hnarrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (hpad : Nat.shiftLeft 1 54 = pad)
    (hmLo : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo)
    (hmHi : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi)
    (heLo : (⟨mLo, 0, true⟩ : B) = eLo)
    (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ := by
  unfold erfcinv2cStep
  generalize erfcinv2cOk T = okFn
  generalize B.cO = cO_n at hmLo hmHi ⊢
  generalize B.cS = cS_n at hmHi ⊢
  dsimp only []
  rw [hnarrow, bsel_false, bsel_true, hT_ok, hpad, hmLo, hmHi, heLo, heHi]

private theorem natMax_cO_sub_pad_aux {cO_n g1 pad : ℕ} (hle : pad ≤ g1) :
    B.natMax cO_n (Nat.sub (Nat.add cO_n g1) pad) = cO_n + g1 - pad := by
  unfold B.natMax; simp only [Nat.add_eq, Nat.sub_eq]
  cases hb : Nat.blt cO_n (cO_n + g1 - pad)
  · rw [bsel_false]
    have : cO_n + g1 - pad ≤ cO_n := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    omega
  · rfl

private theorem natMin_cO_twoS_add_pad_aux {cO_n cS_n g1 pad : ℕ} (hle : g1 + pad ≤ 2 * cS_n) :
    B.natMin (Nat.add cO_n (Nat.shiftLeft cS_n 1)) (Nat.add (Nat.add cO_n g1) pad) =
      cO_n + g1 + pad := by
  have hsh2 : Nat.shiftLeft cS_n 1 = 2 * cS_n := by rw [nat_shl_eq]; ring
  simp only [Nat.add_eq, hsh2]
  unfold B.natMin
  cases hb : Nat.blt (cO_n + 2 * cS_n) (cO_n + g1 + pad)
  · rfl
  · have : cO_n + 2 * cS_n < cO_n + g1 + pad := Eq.mp Nat.blt_eq hb; omega

private theorem hull_mk_eq_of_ok {mLo mHi : ℕ} {eLo eHi : B} {k : Bool}
    (hk : k = true) (heLo : (⟨mLo, 0, true⟩ : B) = eLo) (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    B.hull ⟨mLo, 0, k⟩ ⟨mHi, 0, k⟩ = B.hull eLo eHi := by
  subst hk; subst heLo; subst heHi; rfl

private theorem collar_target_ok_rad {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).ok = true ∧
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 ∧
    Bmem (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
      ((Real.sqrt Real.pi / 2) * (1 - 2 * p.mid)) := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_rad : p.rad = 0 := by unfold B.rad; rw [hp_R]; simp
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hk_ok : halfSqrtPiB.ok = true := halfSqrtPiB_props.1
  have hk_blt : Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true := halfSqrtPiB_props.2.1
  have hmem_k : Bmem halfSqrtPiB (Real.sqrt Real.pi / 2) := by
    unfold halfSqrtPiB; rw [B.fastSqrtPi_eq]; exact Bmem_div Bmem_sqrtPi Bmem_two
  have hk_rad : halfSqrtPiB.rad ≤ 1 / 2 ^ 70 := by
    have hlt := Eq.mp Nat.blt_eq hk_blt
    have hR : (halfSqrtPiB.R : ℝ) ≤ 2 ^ 26 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hlt.le
      rw [nat_shl_eq] at hc; push_cast at hc; linarith
    unfold B.rad
    calc (halfSqrtPiB.R : ℝ) / 2 ^ 96 ≤ 2 ^ 26 / 2 ^ 96 := div_le_div_of_nonneg_right hR hS.le
      _ = 1 / 2 ^ 70 := by norm_num
  have hk_abs : |halfSqrtPiB.mid| + halfSqrtPiB.rad ≤ 2 := by
    have hin := hmem_k hk_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add halfSqrtPiB.mid (Real.sqrt Real.pi / 2)
    have habs : |Real.sqrt Real.pi / 2| = Real.sqrt Real.pi / 2 := abs_of_nonneg (by positivity)
    rw [habs] at htri
    have hsp : Real.sqrt Real.pi / 2 ≤ 1 := by
      have hpi4 : Real.pi ≤ 2 ^ 2 := by linarith [Real.pi_lt_d20]
      have hsp2 : Real.sqrt Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hpi4
      linarith
    have hc_kr : (1 : ℝ) / 2 ^ 70 ≤ 1 / 4 := by norm_num
    linarith
  have h2_mid : B.two.mid = 2 ∧ B.two.rad = 0 := by
    have hlb := B.two_exact.2.1; have hub := B.two_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  have hp_abs : |p.mid| + p.rad ≤ 1 := by
    rw [hp_rad, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad (a := B.two) (b := p) (A := 2) (K := 1)
    (by rw [h2_mid.1, h2_mid.2]; norm_num) hp_abs (by norm_num) (by norm_num)
  rw [B.two_exact.1, hp_ok] at hp2_ok; simp only [band] at hp2_ok
  rw [hp_rad, h2_mid.2] at hp2_rad
  have hp2_rad' : (B.mul B.two p).rad ≤ 4 / 2 ^ 96 := by linarith
  have hp2_mem : Bmem (B.mul B.two p) (2 * p.mid) := Bmem_mul Bmem_two hp_mem
  have hp2_mid_le : |(B.mul B.two p).mid| ≤ 2 := by
    have hin := hp2_mem hp2_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.mul B.two p).mid (2 * p.mid)
    have habs : |2 * p.mid| = 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
    have hlb := B.one_exact.2.1; have hub := B.one_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  obtain ⟨hs_ok, hs_rad⟩ := B_sub_ok_rad (a := B.one) (b := B.mul B.two p)
    (by linarith) (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul B.two p).mid])
  rw [B.one_exact.1, hp2_ok] at hs_ok; simp only [band] at hs_ok
  rw [h1_mid.2, zero_add] at hs_rad
  have hs_mem : Bmem (B.sub B.one (B.mul B.two p)) (1 - 2 * p.mid) := Bmem_sub Bmem_one hp2_mem
  have hs_abs : |(B.sub B.one (B.mul B.two p)).mid| + (B.sub B.one (B.mul B.two p)).rad ≤ 2 := by
    have hin := hs_mem hs_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.sub B.one (B.mul B.two p)).mid (1 - 2 * p.mid)
    have habs : |1 - 2 * p.mid| = 1 - 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
    linarith
  obtain ⟨hT_ok, hT_rad_raw⟩ := B_mul_ok_rad (a := halfSqrtPiB) (b := B.sub B.one (B.mul B.two p))
    hk_abs hs_abs (by norm_num) (by norm_num)
  rw [hk_ok, hs_ok] at hT_ok; simp only [band] at hT_ok
  have hT_rad : (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 := by
    rw [hs_rad] at hT_rad_raw
    have hc : 2 * ((4 : ℝ) / 2 ^ 96) + 2 * (1 / 2 ^ 70) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 68 := by norm_num
    linarith only [hT_rad_raw, hp2_rad', hk_rad, hc]
  exact ⟨hT_ok, hT_rad, Bmem_mul hmem_k hs_mem⟩

private theorem collar_tLo_narrow_acc {T : B} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_lo : 442 / 1000 ≤ tStar) (ht_hi : tStar ≤ 8794 / 10000)
    (ht_spec : erfInt_real_aux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_mem : Bmem T tStar) :
    Nat.blt (Nat.shiftLeft 1 50) T.R = false ∧
    T.lowerBall.ok = true ∧ T.lowerBall.R = 0 ∧ T.lowerBall.mid = T.mid - T.rad ∧
    T.upperBall.ok = true ∧ T.upperBall.R = 0 ∧ T.upperBall.mid = T.mid + T.rad ∧
    |(newtonErfGuess96 T.lowerBall : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hT_in : |tStar - T.mid| ≤ T.rad := hT_mem hT_ok
  have hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false := by
    have hR : (T.R : ℝ) ≤ 2 ^ 28 := by
      have : (T.R : ℝ) / 2 ^ 96 ≤ 2 ^ 28 / 2 ^ 96 := by
        unfold B.rad at hT_rad; exact hT_rad.trans (by norm_num)
      exact (div_le_div_iff_of_pos_right hS).mp this
    have hlt50_R : (T.R : ℝ) < ((Nat.shiftLeft 1 50 : ℕ) : ℝ) := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℝ) ^ 28 < 1 * 2 ^ 50 := by norm_num
      linarith
    have hlt50 : T.R < Nat.shiftLeft 1 50 := (Nat.cast_lt (α := ℝ)).mp hlt50_R
    cases hb : Nat.blt (Nat.shiftLeft 1 50) T.R
    · rfl
    · exfalso; exact lt_asymm hlt50 (Eq.mp Nat.blt_eq hb)
  have hTR_le_TM : T.R ≤ T.M := by
    have hc_tr : (1 : ℝ) / 2 ^ 68 ≤ 1 / 10 := by norm_num
    have hmid_pos : 0 ≤ T.mid - T.rad := by linarith [(abs_le.mp hT_in).2]
    unfold B.mid B.rad at hmid_pos
    have : 0 ≤ ((T.M : ℝ) - 2 ^ 192 - T.R) / 2 ^ 96 := by linarith
    have hnum := (le_div_iff₀ hS).mp this
    have hc_192 : (0 : ℝ) ≤ 2 ^ 192 := by positivity
    have hR : (T.R : ℝ) ≤ T.M := by linarith
    exact (Nat.cast_le (α := ℝ)).mp hR
  have htLo_R : T.lowerBall.R = 0 := Nat.sub_eq_zero_of_le hTR_le_TM
  have htLo_mid : T.lowerBall.mid = T.mid - T.rad := by
    unfold B.lowerBall B.mid B.rad
    simp only [Nat.sub_eq, Nat.cast_sub hTR_le_TM]; ring
  have htHi_mid : T.upperBall.mid = T.mid + T.rad := by
    unfold B.upperBall B.mid B.rad
    simp only [Nat.add_eq, Nat.cast_add]; ring
  have htLo_err : |T.lowerBall.mid - erfInt_real_aux eStar| ≤ 1 / 2 ^ 64 := by
    rw [htLo_mid, ht_spec]
    have h1 := (abs_le.mp hT_in).1; have h2 := (abs_le.mp hT_in).2
    have hr0 : 0 ≤ T.rad := B_rad_nonneg T
    have hc_64 : 2 * ((1 : ℝ) / 2 ^ 68) ≤ 1 / 2 ^ 64 := by norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg1_acc := newtonErfGuess96_acc htLo_R he_lo he_hi
    (ht_spec.symm ▸ ht_lo) (ht_spec.symm ▸ ht_hi) htLo_err
  exact ⟨hT_narrow, hT_ok, htLo_R, htLo_mid, hT_ok, rfl, htHi_mid, hg1_acc⟩

private theorem erfcinv2cStep_collar_ok_rad {T : B} {g1 g2 : ℕ} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_spec : erfInt_real_aux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_in : |tStar - T.mid| ≤ T.rad)
    (hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (htLo_ok : T.lowerBall.ok = true) (htLo_R : T.lowerBall.R = 0)
    (htLo_mid : T.lowerBall.mid = T.mid - T.rad)
    (htHi_ok : T.upperBall.ok = true) (htHi_R : T.upperBall.R = 0)
    (htHi_mid : T.upperBall.mid = T.mid + T.rad)
    (hg1_acc : |(g1 : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45) :
    (erfcinv2cStep T g1 g2).ok = true ∧
    (erfcinv2cStep T g1 g2).rad ≤ 1 / 2 ^ 41 ∧
    |(erfcinv2cStep T g1 g2).mid| + (erfcinv2cStep T g1 g2).rad ≤ 2 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  generalize hpad_def : Nat.shiftLeft 1 54 = pad
  generalize hmLo_def : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo
  generalize hmHi_def : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi
  generalize heLo_def : (⟨mLo, 0, true⟩ : B) = eLo
  generalize heHi_def : (⟨mHi, 0, true⟩ : B) = eHi
  have hstep_eq : erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ :=
    erfcinv2cStep_eq_narrow hT_ok hT_narrow hpad_def hmLo_def hmHi_def heLo_def heHi_def
  have heLo_ok : eLo.ok = true := by rw [← heLo_def]
  have heHi_ok : eHi.ok = true := by rw [← heHi_def]
  have heLo_R : eLo.R = 0 := by rw [← heLo_def]
  have heHi_R : eHi.R = 0 := by rw [← heHi_def]
  have heLo_M : eLo.M = mLo := by rw [← heLo_def]
  have heHi_M : eHi.M = mHi := by rw [← heHi_def]
  have hpad_R : (pad : ℝ) / 2 ^ 96 = 8 / 2 ^ 45 := by
    rw [← hpad_def, nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; norm_num
  have hpad_le_g1 : pad ≤ g1 := by
    have h1 : (pad : ℝ) / 2 ^ 96 ≤ (g1 : ℝ) / 2 ^ 96 := by
      rw [hpad_R]
      have hlo := (abs_le.mp hg1_acc).1
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 47 / 100 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp ((div_le_div_iff_of_pos_right hS).mp h1)
  have hg1_pad_le : g1 + pad ≤ 2 * B.cS := by
    have h1 : ((g1 : ℝ) + pad) / 2 ^ 96 ≤ 2 := by
      rw [add_div, hpad_R]
      have hhi := (abs_le.mp hg1_acc).2
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 9 / 100 := by norm_num
      linarith
    have h2 : ((g1 + pad : ℕ) : ℝ) ≤ ((2 * B.cS : ℕ) : ℝ) := by
      push_cast; rw [cS_eq]; linarith [(div_le_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hmLo_eq : mLo = B.cO + g1 - pad :=
    hmLo_def.symm.trans (natMax_cO_sub_pad_aux hpad_le_g1)
  have hmHi_eq : mHi = B.cO + g1 + pad :=
    hmHi_def.symm.trans (natMin_cO_twoS_add_pad_aux hg1_pad_le)
  clear hmLo_def hmHi_def hg1_pad_le
  have heLo_mid : eLo.mid = (g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45 := by
    unfold B.mid; rw [heLo_M, hmLo_eq]
    have hle : pad ≤ B.cO + g1 := Nat.le_trans hpad_le_g1 (Nat.le_add_left g1 B.cO)
    rw [Nat.cast_sub hle, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heHi_mid : eHi.mid = (g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 := by
    unfold B.mid; rw [heHi_M, hmHi_eq, Nat.cast_add, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heLo_bounds : 1 / 4 ≤ eLo.mid ∧ eLo.mid ≤ eStar - 5 / 2 ^ 45 := by
    rw [heLo_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 22 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have heHi_bounds : eStar + 5 / 2 ^ 45 ≤ eHi.mid ∧ eHi.mid ≤ 192 / 100 := by
    rw [heHi_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 1 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hc_545 : (0 : ℝ) ≤ 5 / 2 ^ 45 := by positivity
  have heLo_rad : eLo.rad = 0 := by unfold B.rad; rw [heLo_R]; simp
  have heHi_rad : eHi.rad = 0 := by unfold B.rad; rw [heHi_R]; simp
  have hchk1 : B.nonneg eLo = true :=
    nonneg_of_zero_le heLo_ok (by unfold B.lbOf; rw [heLo_rad]; linarith [heLo_bounds.1])
  have hchk2 : B.le eLo eHi = true :=
    le_true_of_ubOf_le_lbOf heLo_ok heHi_ok (by
      unfold B.ubOf B.lbOf; rw [heLo_rad, heHi_rad]
      linarith [hc_545, heLo_bounds.2, heHi_bounds.1])
  have hchk3 : B.le eHi B.two = true :=
    le_true_of_ubOf_le_lbOf heHi_ok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, heHi_rad]; linarith [heHi_bounds.2])
  obtain ⟨herfLo_ok, herfLo_rad⟩ := erfInt32_ok_rad (eB := eLo) heLo_ok heLo_R
    heLo_bounds.1 (by linarith [hc_545, heLo_bounds.2])
  obtain ⟨herfHi_ok, herfHi_rad⟩ := erfInt32_ok_rad (eB := eHi) heHi_ok heHi_R
    (by linarith [hc_545, heHi_bounds.1]) (by linarith [heHi_bounds.2])
  have hchk4 : B.le (erfInt32 eLo) T.lowerBall = true := by
    refine le_true_of_ubOf_le_lbOf herfLo_ok htLo_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eLo) Bmem_mid_of_rad_zero) herfLo_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eLo.mid) (b := eStar)
      (by linarith [heLo_bounds.1]) (by linarith [hc_545, heLo_bounds.2]) (by linarith)
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eStar - eLo.mid) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heLo_bounds.2]) (by norm_num)
    have htLo_rad : T.lowerBall.rad = 0 := by unfold B.rad; rw [htLo_R]; simp
    unfold B.ubOf B.lbOf
    rw [htLo_rad, htLo_mid]
    have h1 := (abs_le.mp hin).1; have h2 := (abs_le.mp hT_in).2
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfLo_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hchk5 : B.le T.upperBall (erfInt32 eHi) = true := by
    refine le_true_of_ubOf_le_lbOf htHi_ok herfHi_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eHi) Bmem_mid_of_rad_zero) herfHi_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eStar) (b := eHi.mid)
      (by linarith) (by linarith [hc_545, heHi_bounds.1]) heHi_bounds.2
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eHi.mid - eStar) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heHi_bounds.1]) (by norm_num)
    have htHi_rad : T.upperBall.rad = 0 := by unfold B.rad; rw [htHi_R]; simp
    unfold B.ubOf B.lbOf
    rw [htHi_rad, htHi_mid]
    have h1 := (abs_le.mp hin).2; have h2 := (abs_le.mp hT_in).1
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfHi_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hokBracket : erfcinv2cOk T eLo eHi = true :=
    band_eq_true_iff.mpr ⟨band_eq_true_iff.mpr ⟨hchk1, hchk2⟩,
      band_eq_true_iff.mpr ⟨hchk3, band_eq_true_iff.mpr ⟨hchk4, hchk5⟩⟩⟩
  have hmLo_le_mHi : eLo.M ≤ eHi.M := by
    rw [heLo_M, heHi_M, hmLo_eq, hmHi_eq]
    exact (Nat.sub_le (B.cO + g1) pad).trans (Nat.le_add_right (B.cO + g1) pad)
  have heB_eq : erfcinv2cStep T g1 g2 = B.hull eLo eHi :=
    hstep_eq.trans (hull_mk_eq_of_ok hokBracket heLo_def heHi_def)
  obtain ⟨heB_ok, heB_rad, heB_lb, heB_ub⟩ :=
    B_hull_rad_zero_ok_rad (a := eLo) (b := eHi) heLo_R heHi_R hmLo_le_mHi
  rw [heLo_ok, heHi_ok] at heB_ok; simp only [band] at heB_ok
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_eq ⊢
  clear heB_def hstep_eq hokBracket
  rw [← heB_eq] at heB_ok heB_rad heB_lb heB_ub
  have heB_rad_41 : eB.rad ≤ 1 / 2 ^ 41 := by
    rw [heLo_mid, heHi_mid] at heB_rad
    have hdiff : ((g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 - ((g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45)) / 2 = 8 / 2 ^ 45 := by ring
    rw [hdiff] at heB_rad
    have hc : (8 : ℝ) / 2 ^ 45 + 3 / 2 ^ 96 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [heB_rad, hc]
  have heB_abs2 : |eB.mid| + eB.rad ≤ 2 := by
    unfold B.lbOf at heB_lb
    unfold B.ubOf at heB_ub
    have hc3 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 100 := by norm_num
    have heB_rad_nn : 0 ≤ eB.rad := B_rad_nonneg eB
    rw [abs_of_nonneg (by linarith only [heLo_bounds.1, heB_lb, hc3, heB_rad_nn])]
    linarith only [heHi_bounds.2, heB_ub, hc3]
  exact ⟨heB_ok, heB_rad_41, heB_abs2⟩

theorem YValLeft_ok_invV_near_collar {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (YValLeft p).ok = true ∧ B.invV (YValLeft p) = true := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hneq_half : B.exactEq p B.half = false := by
    cases heq : B.exactEq p B.half
    · rfl
    · exfalso; have := B.exactEq_sound heq hp_mem Bmem_half; linarith
  obtain ⟨he_lo, he_hi, ht_lo, ht_hi⟩ := e_ext_collar_bounds hp_lo hp_hi
  have ht_spec : erfInt_real_aux (e_ext p.mid) = (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) :=
    (e_ext_spec hc_lo3 (by linarith)).2
  generalize heStar_def : e_ext p.mid = eStar at he_lo he_hi ht_spec
  generalize htStar_def : (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) = tStar at ht_lo ht_hi ht_spec
  obtain ⟨hT_ok, hT_rad, hT_mem_raw⟩ := collar_target_ok_rad hp_ok hp_R hp_lo hp_hi
  rw [htStar_def] at hT_mem_raw
  have hy_eq_raw : YValLeft p =
      expNeg32 (B.sq (erfcinv2cStep (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).lowerBall)
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).upperBall))) := by
    unfold YValLeft
    rw [hneq_half, bsel_false, erfcinv2c_eq_step, hneq_half, bsel_false]
    rfl
  generalize hT_def : B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)) = T at hT_ok hT_rad hT_mem_raw hy_eq_raw
  clear hT_def
  obtain ⟨hT_narrow, htLo_ok, htLo_R, htLo_mid, htHi_ok, htHi_R, htHi_mid, hg1_acc⟩ :=
    collar_tLo_narrow_acc he_lo he_hi ht_lo ht_hi ht_spec hT_ok hT_rad hT_mem_raw
  generalize hg1_def : newtonErfGuess96 T.lowerBall = g1 at hg1_acc hy_eq_raw
  generalize hg2_def : newtonErfGuess96 T.upperBall = g2 at hy_eq_raw
  clear hg1_def hg2_def
  obtain ⟨heB_ok, heB_rad_41, heB_abs2⟩ :=
    erfcinv2cStep_collar_ok_rad (g1 := g1) (g2 := g2) he_lo he_hi ht_spec
      hT_ok hT_rad (hT_mem_raw hT_ok) hT_narrow htLo_ok htLo_R htLo_mid htHi_ok htHi_R htHi_mid hg1_acc
  have heB_mem_raw : Bmem (erfcinv2cStep T g1 g2) eStar := by
    rw [← heStar_def]
    exact Bmem_erfcinv2cStep g1 g2 (htStar_def ▸ hT_mem_raw) hc_lo3 hc_hi2
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_ok heB_rad_41 heB_abs2 heB_mem_raw hy_eq_raw
  clear heB_def
  obtain ⟨hu_ok, hu_rad⟩ := B_sq_ok_rad (a := eB) (K := 2) heB_abs2
  rw [heB_ok] at hu_ok
  have hu_mem : Bmem (B.sq eB) (eStar ^ 2) := Bmem_sq heB_mem_raw
  generalize huB_def : B.sq eB = uB at hu_ok hu_rad hu_mem hy_eq_raw
  clear huB_def
  have hu_rad_38 : uB.rad ≤ 1 / 2 ^ 38 := by
    have hc : 4 * ((1 : ℝ) / 2 ^ 41) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 38 := by norm_num
    linarith only [hu_rad, heB_rad_41, hc]
  have hu_in := hu_mem hu_ok; unfold Bin at hu_in
  have heStar_sq_lo : 1 / 5 ≤ eStar ^ 2 := by nlinarith only [he_lo]
  have heStar_sq_hi : eStar ^ 2 ≤ 37 / 10 := by nlinarith only [he_lo, he_hi]
  have hc_u38 : 2 * ((1 : ℝ) / 2 ^ 38) ≤ 1 / 10 := by norm_num
  have hu_lb : 0 ≤ uB.lbOf := by
    unfold B.lbOf; have h := (abs_le.mp hu_in).2; linarith only [h, heStar_sq_lo, hu_rad_38, hc_u38]
  have hu_ub : uB.ubOf ≤ 4 := by
    unfold B.ubOf; have h := (abs_le.mp hu_in).1; linarith only [h, heStar_sq_hi, hu_rad_38, hc_u38]
  obtain ⟨hexp_ok, hexp_rad⟩ := expNeg32_ok_rad hu_ok hu_mem hu_lb hu_ub
    (hu_rad_38.trans (by norm_num))
  rw [← hy_eq_raw] at hexp_ok hexp_rad
  have hy_mem : Bmem (YValLeft p) (Y_ext p.mid) := YValLeft_ext_sound hp_mem hc_lo3 hc_hi2
  generalize hyB_def : YValLeft p = yB at hexp_ok hexp_rad hy_mem ⊢
  clear hyB_def hy_eq_raw
  refine ⟨hexp_ok, ?_⟩
  have hy_rad : yB.rad ≤ 1 / 2 ^ 13 := by
    have hc : (2 : ℝ) ^ 46 / 2 ^ 96 + 2 ^ 24 * (1 / 2 ^ 38) + 2 ^ 30 / 2 ^ 96 ≤ 1 / 2 ^ 13 := by norm_num
    linarith only [hexp_rad, hu_rad_38, hc]
  have hy_in := hy_mem hexp_ok; unfold Bin at hy_in
  have hy_val_lb : 1 / 64 ≤ Y_ext p.mid := by
    unfold Y_ext; rw [heStar_def]; exact exp_neg_ge_of_le_37_10 heStar_sq_hi
  have hc13 : (1 : ℝ) / 2 ^ 13 ≤ 1 / 256 := by norm_num
  have hmid_pos : 1 / 128 ≤ yB.mid := by
    have h := (abs_le.mp hy_in).2; linarith only [h, hy_val_lb, hy_rad, hc13]
  have hy_rad_lt : yB.rad < |yB.mid| := by
    rw [abs_of_nonneg (by linarith only [hmid_pos])]
    linarith only [hy_rad, hc13, hmid_pos]
  rw [← am_eq_abs_mid] at hy_rad_lt
  unfold B.rad at hy_rad_lt
  have hlt_R : (yB.R : ℝ) < B.am yB :=
    (div_lt_div_iff_of_pos_right hS).mp hy_rad_lt
  have hlt_nat : yB.R < B.am yB := (Nat.cast_lt (α := ℝ)).mp hlt_R
  exact Nat.blt_eq.mpr hlt_nat

end

end YuHalf.Profile.NewtonOk

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Profile.IsoProfile`: Universal `C^{1,1}` Concave Symmetric Profile `S_iso` (Section 4)

Defines the real Gaussian-collar isoperimetric profile `S_iso : ℝ → ℝ` on `[0, 1]` and proves
soundness of all pure-core evaluators in `YuHalf.Cert.ProfileEval`:
* `erfInt_real e := ∫ t in (0 : ℝ)..e, Real.exp (-t²)` on `[0, 2]`.
* `e_iso c ∈ [0, 2]` on `c ∈ [1/256, 1/2]` solving `erfInt_real (e_iso c) = (√π / 2)(1 - 2c)`
  (defined via IVT on the compact interval `[0, 2]` — zero improper integrals needed because
  `S_iso` uses the linear collar `κ₀ c` on `[0, 1/256]`!).
* `Y_iso c := Real.exp (-(e_iso c)²)` and `Y_iso_deriv c := 2 √π (e_iso c)` on `[1/256, 1/2]`.
* Glued symmetric `C^{1,1}` profile `S_iso`, its continuous first derivative `S_iso_deriv`,
  and its piecewise-continuous second derivative `S_iso_deriv2` on `(0, 1) \ {a₁, a₂, 1-a₂, 1-a₁}`.
* `C^{1,1}` quadratic Taylor lower bound `c11_taylor_lower` across knots (Lemma 4.1(4)).
-/

namespace YuHalf.Profile

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

noncomputable section

/-! ## Finite Error-Integral `∫₀ᵉ exp(-t²) dt` and Compact Inverse `e_iso` on `[1/256, 1/2]` -/

def a1_iso : ℝ := 1 / 256
def a2_iso : ℝ := 1 / 4

noncomputable def erfInt_real (e : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..e, Real.exp (-(t ^ 2))

theorem Bmem_expNeg32 {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (expNeg32 uB) (Real.exp (-u)) :=
  Bmem_expNeg32_aux hu

theorem Bmem_erfInt32 {eB : B} {e : ℝ} (he : Bmem eB e) :
    Bmem (erfInt32 eB) (erfInt_real e) :=
  Bmem_erfInt32_aux he

/-- Unique root `e ∈ [0, 2]` of `erfInt_real e = (√π / 2)(1 - 2c)` for `c ∈ [1/256, 1/2]`. -/
noncomputable def e_iso (c : ℝ) : ℝ :=
  if h : ∃ e ∈ Set.Icc (0 : ℝ) 2,
      erfInt_real e = (Real.sqrt Real.pi / 2) * (1 - 2 * c)
  then Classical.choose h
  else 0

theorem e_iso_eq_e_ext {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    e_iso c = e_ext c := by
  have hc_lo : 3 / 1024 ≤ c := by unfold a1_iso at hc0; linarith
  have hc_hi : c ≤ 1021 / 1024 := by linarith
  have hspec := e_ext_spec hc_lo hc_hi
  have hnn := e_ext_nonneg hc_lo hc1
  have hex : ∃ e ∈ Set.Icc (0 : ℝ) 2,
      erfInt_real e = (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
    ⟨e_ext c, ⟨hnn, hspec.1.2⟩, hspec.2⟩
  unfold e_iso
  rw [dif_pos hex]
  exact erfInt_strictMono.injective ((Classical.choose_spec hex).2.trans hspec.2.symm)

theorem e_iso_spec {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    e_iso c ∈ Set.Icc (0 : ℝ) 2 ∧
    erfInt_real (e_iso c) = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
  rw [e_iso_eq_e_ext hc0 hc1]
  have hc_lo : 3 / 1024 ≤ c := by unfold a1_iso at hc0; linarith
  have hspec := e_ext_spec hc_lo (by linarith)
  exact ⟨⟨e_ext_nonneg hc_lo hc1, hspec.1.2⟩, hspec.2⟩

theorem Bmem_erfcinv2c {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2c cB) (e_iso c) := by
  rw [e_iso_eq_e_ext hc0 hc1]
  exact Bmem_erfcinv2c_ext hc (by unfold a1_iso at hc0; linarith) hc1

/-! ## `Y_iso`, Knots `a₁ = 1/256, a₂ = 1/4`, and `S_iso` -/

noncomputable def Y_iso (c : ℝ) : ℝ :=
  Real.exp (-(e_iso c) ^ 2)

noncomputable def Y_iso_deriv (c : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * e_iso c

theorem Y_iso_pos (c : ℝ) : 0 < Y_iso c := by
  unfold Y_iso; positivity

theorem Y_iso_eq_Y_ext {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Y_iso c = Y_ext c := by
  unfold Y_iso Y_ext; rw [e_iso_eq_e_ext hc0 hc1]

theorem Y_iso_deriv_eq_Y_ext_deriv {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Y_iso_deriv c = Y_ext_deriv c := by
  unfold Y_iso_deriv Y_ext_deriv; rw [e_iso_eq_e_ext hc0 hc1]

private theorem e_iso_half : e_iso (1 / 2) = 0 := by
  rw [e_iso_eq_e_ext (by unfold a1_iso; norm_num) le_rfl, e_ext_half]

private theorem Y_iso_half : Y_iso (1 / 2) = 1 := by
  unfold Y_iso; rw [e_iso_half]; norm_num

private theorem Y_iso_deriv_half : Y_iso_deriv (1 / 2) = 0 := by
  unfold Y_iso_deriv; rw [e_iso_half]; ring

theorem Y_iso_hasDerivAt {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    HasDerivWithinAt Y_iso (Y_iso_deriv c) (Set.Icc a1_iso (1 / 2)) c := by
  have hc_lo : 3 / 1024 < c := by unfold a1_iso at hc0; linarith
  have hc_hi : c < 1021 / 1024 := by linarith
  rw [Y_iso_deriv_eq_Y_ext_deriv hc0 hc1]
  exact (Y_ext_hasDerivAt hc_lo hc_hi).hasDerivWithinAt.congr
    (fun x hx => Y_iso_eq_Y_ext hx.1 hx.2) (Y_iso_eq_Y_ext hc0 hc1)

private theorem YValDerivLeft_eq_of_ne_half {cB eB : B}
    (hne : B.exactEq cB B.half = false) (he : erfcinv2c cB = eB) :
    YValDerivLeft cB = (expNeg32 (B.sq eB), B.mul (B.mul B.two B.fastSqrtPi) eB) := by
  subst he
  unfold YValDerivLeft
  generalize erfcinv2c cB = eB
  rw [hne, bsel_false]

private theorem YValDerivLeft_eq_of_half {cB : B}
    (heq : B.exactEq cB B.half = true) :
    YValDerivLeft cB = (B.one, B.zero) := by
  unfold YValDerivLeft
  generalize erfcinv2c cB = eB
  rw [heq, bsel_true]

theorem YValDerivLeft_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    let (yB, ypB) := YValDerivLeft cB
    Bmem yB (Y_iso c) ∧ Bmem ypB (Y_iso_deriv c) := by
  cases heq : B.exactEq cB B.half
  · have he := Bmem_erfcinv2c hc hc0 hc1
    generalize he_def : erfcinv2c cB = eB at he
    rw [YValDerivLeft_eq_of_ne_half heq he_def]
    dsimp only []
    refine ⟨?_, ?_⟩
    · unfold Y_iso
      exact Bmem_expNeg32 (Bmem_sq he)
    · unfold Y_iso_deriv
      rw [B.fastSqrtPi_eq]
      exact Bmem_mul (Bmem_mul Bmem_two Bmem_sqrtPi) he
  · rw [YValDerivLeft_eq_of_half heq]
    dsimp only []
    have hc_eq : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_eq, Y_iso_half, Y_iso_deriv_half]
    exact ⟨Bmem_one, Bmem_zero⟩

noncomputable def wY1_real : ℝ := Y_iso a1_iso - a1_iso * Y_iso_deriv a1_iso
noncomputable def wY2_real : ℝ := Y_iso a2_iso - a2_iso * Y_iso_deriv a2_iso
noncomputable def rho_iso_real : ℝ := wY2_real / (wY2_real - wY1_real)
noncomputable def kap0_iso_real : ℝ :=
  Y_iso_deriv a2_iso + rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv a2_iso)

theorem Bmem_cA1 : Bmem cA1 a1_iso := by
  simpa [cA1, a1_iso] using Bmem_ofRat 1 256

theorem Bmem_cA2 : Bmem cA2 a2_iso := by
  simpa [cA2, a2_iso] using Bmem_ofRat 1 4

theorem Bmem_cY1 : Bmem cY1 (Y_iso a1_iso) :=
  (YValDerivLeft_sound Bmem_cA1 le_rfl (by unfold a1_iso; norm_num)).1

theorem Bmem_cY1p : Bmem cY1p (Y_iso_deriv a1_iso) :=
  (YValDerivLeft_sound Bmem_cA1 le_rfl (by unfold a1_iso; norm_num)).2

theorem Bmem_cY2 : Bmem cY2 (Y_iso a2_iso) :=
  (YValDerivLeft_sound Bmem_cA2 (by unfold a1_iso a2_iso; norm_num)
    (by unfold a2_iso; norm_num)).1

theorem Bmem_cY2p : Bmem cY2p (Y_iso_deriv a2_iso) :=
  (YValDerivLeft_sound Bmem_cA2 (by unfold a1_iso a2_iso; norm_num)
    (by unfold a2_iso; norm_num)).2

private theorem Bmem_wY1 : Bmem wY1 wY1_real :=
  Bmem_sub Bmem_cY1 (Bmem_mul Bmem_cA1 Bmem_cY1p)

private theorem Bmem_wY2 : Bmem wY2 wY2_real :=
  Bmem_sub Bmem_cY2 (Bmem_mul Bmem_cA2 Bmem_cY2p)

theorem Bmem_rhoIso : Bmem rhoIso rho_iso_real :=
  Bmem_div Bmem_wY2 (Bmem_sub Bmem_wY2 Bmem_wY1)

theorem Bmem_kap0Iso : Bmem kap0Iso kap0_iso_real :=
  Bmem_add Bmem_cY2p (Bmem_mul Bmem_rhoIso (Bmem_sub Bmem_cY1p Bmem_cY2p))

theorem rho_iso_gt_one_aux : 1 < rho_iso_real := by
  have hlt : B.lt B.one fastRhoIso = true := by decide +kernel
  exact B.lt_sound hlt Bmem_one (fastRhoIso_eq.symm ▸ Bmem_rhoIso)

theorem kap0_iso_pos_aux : 0 < kap0_iso_real := by
  have hpos : B.pos fastKap0Iso = true := by decide +kernel
  exact B.pos_sound hpos (fastKap0Iso_eq.symm ▸ Bmem_kap0Iso)

private theorem wY2_sub_wY1_ne_zero : wY2_real - wY1_real ≠ 0 := by
  intro h0
  have hgt := rho_iso_gt_one_aux
  unfold rho_iso_real at hgt
  rw [h0, div_zero] at hgt
  linarith

/-- Left half `[0, 1/2]` of the universal `C^{1,1}` profile `S_iso`. -/
noncomputable def S_iso_left (c : ℝ) : ℝ :=
  if c ≤ a1_iso then
    kap0_iso_real * c
  else if c ≤ a2_iso then
    kap0_iso_real * c - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (c - a1_iso) - Y_iso c)
  else
    Y_iso c

/-- Universal symmetric `C^{1,1}` profile `S_iso : ℝ → ℝ` on `[0, 1]`. -/
noncomputable def S_iso (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_left c else S_iso_left (1 - c)

/-- Continuous first derivative `S_iso'` on `[0, 1]`. -/
noncomputable def S_iso_deriv_left (c : ℝ) : ℝ :=
  if c ≤ a1_iso then
    kap0_iso_real
  else if c ≤ a2_iso then
    kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv c)
  else
    Y_iso_deriv c

noncomputable def S_iso_deriv (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_deriv_left c else -S_iso_deriv_left (1 - c)

/-- Piecewise second derivative `S_iso''` on `(0, 1) \ {a₁, a₂, 1-a₂, 1-a₁}`. -/
noncomputable def S_iso_deriv2_left (c : ℝ) : ℝ :=
  if c < a1_iso then 0
  else if c < a2_iso then -(2 * Real.pi * rho_iso_real) / Y_iso c
  else -(2 * Real.pi) / Y_iso c

noncomputable def S_iso_deriv2 (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_deriv2_left c else S_iso_deriv2_left (1 - c)

/-! ## Analytical Properties of `S_iso` (Lemma 4.1) & Evaluator Soundness -/

theorem S_iso_symm (c : ℝ) : S_iso (1 - c) = S_iso c := by
  unfold S_iso
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [if_neg (by linarith : ¬ 1 - c ≤ 1 / 2), if_pos hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [if_pos (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), if_pos le_rfl, h]
  · rw [if_pos (by linarith : 1 - c ≤ 1 / 2), if_neg (by linarith : ¬ c ≤ 1 / 2)]

theorem S_iso_deriv2_symm (c : ℝ) : S_iso_deriv2 (1 - c) = S_iso_deriv2 c := by
  unfold S_iso_deriv2
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [if_neg (by linarith : ¬ 1 - c ≤ 1 / 2), if_pos hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [if_pos (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), if_pos le_rfl, h]
  · rw [if_pos (by linarith : 1 - c ≤ 1 / 2), if_neg (by linarith : ¬ c ≤ 1 / 2)]

theorem S_iso_deriv_symm (c : ℝ) : S_iso_deriv (1 - c) = -S_iso_deriv c := by
  unfold S_iso_deriv
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [if_neg (by linarith : ¬ 1 - c ≤ 1 / 2), if_pos hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [if_pos (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), if_pos le_rfl, h]
    unfold S_iso_deriv_left
    rw [if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num), Y_iso_deriv_half, neg_zero]
  · rw [if_pos (by linarith : 1 - c ≤ 1 / 2), if_neg (by linarith : ¬ c ≤ 1 / 2), neg_neg]

theorem S_iso_zero : S_iso 0 = 0 := by
  unfold S_iso S_iso_left
  rw [if_pos (by norm_num), if_pos (by unfold a1_iso; norm_num), mul_zero]

theorem S_iso_one : S_iso 1 = 0 := by
  rw [← sub_self 1, ← zero_add (1 - 1)]; simpa using (S_iso_symm 0).trans S_iso_zero

theorem S_iso_half : S_iso (1 / 2) = 1 := by
  unfold S_iso S_iso_left
  rw [if_pos le_rfl, if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num)]
  exact Y_iso_half

theorem S_iso_linear_collar {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ a1_iso) :
    S_iso c = kap0_iso_real * c := by
  let _ := hc0
  unfold S_iso S_iso_left
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a1_iso; norm_num)
  rw [if_pos hhalf, if_pos hc1]

private noncomputable def sPiece2 (c : ℝ) : ℝ :=
  kap0_iso_real * c - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (c - a1_iso) - Y_ext c)

private noncomputable def sPiece2Deriv (c : ℝ) : ℝ :=
  kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_ext_deriv c)

private theorem knot_a2_val : sPiece2 a2_iso = Y_ext a2_iso := by
  have hY : Y_ext a2_iso = Y_iso a2_iso :=
    (Y_iso_eq_Y_ext (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)).symm
  rw [hY]
  unfold sPiece2
  rw [hY]
  have hmul : rho_iso_real * (wY2_real - wY1_real) = wY2_real :=
    div_mul_cancel₀ wY2_real wY2_sub_wY1_ne_zero
  calc kap0_iso_real * a2_iso -
        rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - Y_iso a2_iso)
      = a2_iso * Y_iso_deriv a2_iso + rho_iso_real * (wY2_real - wY1_real) := by
          unfold kap0_iso_real wY1_real wY2_real; ring
    _ = a2_iso * Y_iso_deriv a2_iso + wY2_real := by rw [hmul]
    _ = Y_iso a2_iso := by unfold wY2_real; ring

private theorem knot_a2_deriv : sPiece2Deriv a2_iso = Y_ext_deriv a2_iso := by
  have hYp : Y_ext_deriv a2_iso = Y_iso_deriv a2_iso :=
    (Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)).symm
  unfold sPiece2Deriv kap0_iso_real
  rw [hYp]
  ring

private theorem S_iso_eq_sPiece2 {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso c = sPiece2 c := by
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a2_iso; norm_num)
  unfold S_iso S_iso_left sPiece2
  rw [if_pos hhalf]
  rcases hc0.eq_or_lt with rfl | hlt
  · rw [if_pos le_rfl, ← Y_iso_eq_Y_ext le_rfl hhalf]; ring
  · rw [if_neg (not_le.mpr hlt), if_pos hc1, Y_iso_eq_Y_ext hc0 hhalf]

private theorem S_iso_deriv_eq_sPiece2Deriv {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso_deriv c = sPiece2Deriv c := by
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a2_iso; norm_num)
  unfold S_iso_deriv S_iso_deriv_left sPiece2Deriv
  rw [if_pos hhalf]
  rcases hc0.eq_or_lt with rfl | hlt
  · rw [if_pos le_rfl, ← Y_iso_deriv_eq_Y_ext_deriv le_rfl hhalf]; ring
  · rw [if_neg (not_le.mpr hlt), if_pos hc1, Y_iso_deriv_eq_Y_ext_deriv hc0 hhalf]

private theorem Y_ext_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    Y_ext (1 - c) = Y_ext c := by
  unfold Y_ext
  rw [e_ext_symm hc0 hc1, neg_sq]

private theorem Y_ext_deriv_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    Y_ext_deriv (1 - c) = -Y_ext_deriv c := by
  unfold Y_ext_deriv
  rw [e_ext_symm hc0 hc1]
  ring

theorem S_iso_eq_Y_ext_mid {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4) :
    S_iso c = Y_ext c := by
  have hknot2 : kap0_iso_real * a2_iso -
      rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - Y_iso a2_iso) =
      Y_ext a2_iso := by
    have hY := Y_iso_eq_Y_ext (c := a2_iso) (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)
    exact (congrArg (fun y => kap0_iso_real * a2_iso -
      rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - y)) hY).trans knot_a2_val
  unfold S_iso S_iso_left
  by_cases hhalf : c ≤ 1 / 2
  · rw [if_pos hhalf]
    rcases hc0.eq_or_lt with rfl | hlt
    · rw [if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hhalf]
  · rw [if_neg hhalf]
    have h1mc_hi : 1 - c < 1 / 2 := by linarith
    have h1mc_lo : a2_iso ≤ 1 - c := by unfold a2_iso; linarith
    have hYsym : Y_ext (1 - c) = Y_ext c :=
      Y_ext_symm (by unfold a2_iso at hc0; linarith) (by linarith)
    rw [← hYsym]
    rcases h1mc_lo.eq_or_lt with heq | hlt
    · rw [← heq, if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) h1mc_hi.le]

theorem S_iso_deriv_eq_Y_ext_deriv_mid {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4) :
    S_iso_deriv c = Y_ext_deriv c := by
  have hknot2 : kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv a2_iso) =
      Y_ext_deriv a2_iso := by
    have hYp := Y_iso_deriv_eq_Y_ext_deriv (c := a2_iso) (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)
    exact (congrArg (fun y => kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - y)) hYp).trans knot_a2_deriv
  unfold S_iso_deriv S_iso_deriv_left
  by_cases hhalf : c ≤ 1 / 2
  · rw [if_pos hhalf]
    rcases hc0.eq_or_lt with rfl | hlt
    · rw [if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso at *; linarith) hhalf]
  · rw [if_neg hhalf]
    have h1mc_hi : 1 - c < 1 / 2 := by linarith
    have h1mc_lo : a2_iso ≤ 1 - c := by unfold a2_iso; linarith
    have hYsym : Y_ext_deriv (1 - c) = -Y_ext_deriv c :=
      Y_ext_deriv_symm (by unfold a2_iso at hc0; linarith) (by linarith)
    have hneg : Y_ext_deriv c = -Y_ext_deriv (1 - c) := by linarith
    rw [hneg]; congr 1
    rcases h1mc_lo.eq_or_lt with heq | hlt
    · rw [← heq, if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso at *; linarith) h1mc_hi.le]

private theorem sPiece2_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt sPiece2 (sPiece2Deriv c) c := by
  unfold sPiece2 sPiece2Deriv
  have h1 : HasDerivAt (fun x => kap0_iso_real * x) (kap0_iso_real * 1) c :=
    (hasDerivAt_id c).const_mul kap0_iso_real
  have h2 : HasDerivAt (fun x => Y_iso a1_iso + Y_iso_deriv a1_iso * (x - a1_iso) - Y_ext x)
      (0 + Y_iso_deriv a1_iso * 1 - Y_ext_deriv c) c :=
    ((hasDerivAt_const c (Y_iso a1_iso)).add
      (((hasDerivAt_id c).sub_const a1_iso).const_mul (Y_iso_deriv a1_iso))).sub
      (Y_ext_hasDerivAt hc0 hc1)
  exact (h1.sub (h2.const_mul rho_iso_real)).congr_deriv (by ring)

private theorem hasDerivAt_glue_at {f g1 g2 : ℝ → ℝ} {p d : ℝ} {s1 s2 : Set ℝ}
    (hs1 : s1 ∈ nhds p) (hs2 : s2 ∈ nhds p)
    (hg1 : HasDerivAt g1 d p) (hg2 : HasDerivAt g2 d p)
    (heq1 : ∀ x ∈ s1, x ≤ p → f x = g1 x)
    (heq2 : ∀ x ∈ s2, p ≤ x → f x = g2 x) :
    HasDerivAt f d p := by
  have hw1 : HasDerivWithinAt f d (Set.Iic p) p := by
    have h := hg1.hasDerivWithinAt (s := Set.Iic p)
    rw [← hasDerivWithinAt_inter hs1] at h ⊢
    exact h.congr (fun x hx => heq1 x hx.2 hx.1) (heq1 p (mem_of_mem_nhds hs1) le_rfl)
  have hw2 : HasDerivWithinAt f d (Set.Ici p) p := by
    have h := hg2.hasDerivWithinAt (s := Set.Ici p)
    rw [← hasDerivWithinAt_inter hs2] at h ⊢
    exact h.congr (fun x hx => heq2 x hx.2 hx.1) (heq2 p (mem_of_mem_nhds hs2) le_rfl)
  exact (hw1.union hw2).hasDerivAt (Filter.univ_mem' (fun x => le_total x p))

private theorem S_iso_hasDerivAt_lt_3_4 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 3 / 4) :
    HasDerivAt S_iso (S_iso_deriv c) c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hd : S_iso_deriv c = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left
      rw [if_pos (by unfold a1_iso at hlt1; linarith), if_pos hlt1.le]
    rw [hd]
    have hlin : HasDerivAt (fun x => kap0_iso_real * x) kap0_iso_real c :=
      ((hasDerivAt_id c).const_mul kap0_iso_real).congr_deriv (by ring)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc0 hlt1] with x hx
    exact S_iso_linear_collar hx.1.le hx.2.le
  · have hd : S_iso_deriv a1_iso = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left
      rw [if_pos (by unfold a1_iso; norm_num), if_pos le_rfl]
    rw [hd]
    have hd2 : sPiece2Deriv a1_iso = kap0_iso_real := by
      unfold sPiece2Deriv
      rw [← Y_iso_deriv_eq_Y_ext_deriv le_rfl (by unfold a1_iso; norm_num)]; ring
    exact hasDerivAt_glue_at
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (0 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (3 / 1024 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (((hasDerivAt_id a1_iso).const_mul kap0_iso_real).congr_deriv (by ring))
      ((sPiece2_hasDerivAt (by unfold a1_iso; norm_num) (by unfold a1_iso; norm_num)).congr_deriv hd2)
      (fun x hx hle => S_iso_linear_collar hx.1.le hle)
      (fun x hx hge => S_iso_eq_sPiece2 hge hx.2.le)
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · rw [S_iso_deriv_eq_sPiece2Deriv hgt1.le hlt2.le]
      refine (sPiece2_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact S_iso_eq_sPiece2 hx.1.le hx.2.le
    · rw [S_iso_deriv_eq_Y_ext_deriv_mid le_rfl (by unfold a2_iso; norm_num)]
      exact hasDerivAt_glue_at
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        ((sPiece2_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).congr_deriv knot_a2_deriv)
        (Y_ext_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num))
        (fun x hx hle => S_iso_eq_sPiece2 hx.1.le hle)
        (fun x hx hge => S_iso_eq_Y_ext_mid hge hx.2.le)
    · rw [S_iso_deriv_eq_Y_ext_deriv_mid hgt2.le hc1.le]
      refine (Y_ext_hasDerivAt (by unfold a2_iso at hgt2; linarith) (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact S_iso_eq_Y_ext_mid hx.1.le hx.2.le

theorem S_iso_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt S_iso (S_iso_deriv c) c := by
  by_cases hc34 : c < 3 / 4
  · exact S_iso_hasDerivAt_lt_3_4 hc0 hc34
  · have h1mc0 : 0 < 1 - c := by linarith
    have h1mc34 : 1 - c < 3 / 4 := by linarith
    have hcomp := (S_iso_hasDerivAt_lt_3_4 h1mc0 h1mc34).comp c
      (((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring : (0 : ℝ) - 1 = -1))
    have hfn : (S_iso ∘ fun x => 1 - x) = S_iso := by
      ext x; exact S_iso_symm x
    rw [hfn, S_iso_deriv_symm c] at hcomp
    exact hcomp.congr_deriv (by ring)

theorem S_iso_continuousOn : ContinuousOn S_iso (Set.Icc 0 1) := by
  intro c hc
  rcases hc.1.eq_or_lt with rfl | hc0
  · have hlin : ContinuousWithinAt (fun x => kap0_iso_real * x) (Set.Icc 0 1) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_zero, mul_zero])
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by unfold a1_iso; norm_num : (0 : ℝ) < a1_iso)] with x hx hxIcc
    exact S_iso_linear_collar hxIcc.1 (le_of_lt hx)
  · rcases hc.2.eq_or_lt with rfl | hc1
    · have hlin : ContinuousWithinAt (fun x => kap0_iso_real * (1 - x)) (Set.Icc 0 1) 1 :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
      refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_one]; ring)
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (by unfold a1_iso; norm_num : (1 : ℝ) - a1_iso < 1)] with x hx hxIcc
      have hx_gt : 1 - a1_iso < x := hx
      have hsym := (S_iso_symm x).symm
      exact hsym.trans (S_iso_linear_collar (by linarith [hxIcc.2]) (by linarith))
    · exact (S_iso_hasDerivAt hc0 hc1).continuousAt.continuousWithinAt

private theorem continuousAt_glue_at {f g1 g2 : ℝ → ℝ} {p : ℝ} {s1 s2 : Set ℝ}
    (hs1 : s1 ∈ nhds p) (hs2 : s2 ∈ nhds p)
    (hg1 : ContinuousAt g1 p) (hg2 : ContinuousAt g2 p)
    (heq1 : ∀ x ∈ s1, x ≤ p → f x = g1 x)
    (heq2 : ∀ x ∈ s2, p ≤ x → f x = g2 x) :
    ContinuousAt f p := by
  rw [Metric.continuousAt_iff] at hg1 hg2 ⊢
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp hs1
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.mem_nhds_iff.mp hs2
  intro ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hg1 ε hε
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hg2 ε hε
  refine ⟨min (min r1 r2) (min δ1 δ2),
    lt_min (lt_min hr1_pos hr2_pos) (lt_min hδ1_pos hδ2_pos), ?_⟩
  intro x hx
  have hfp1 : f p = g1 p := heq1 p (mem_of_mem_nhds hs1) le_rfl
  have hfp2 : f p = g2 p := heq2 p (mem_of_mem_nhds hs2) le_rfl
  rcases le_total x p with hle | hge
  · have hx1 : x ∈ s1 := hr1 (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _)))
    rw [heq1 x hx1 hle, hfp1]
    exact hδ1 (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _)))
  · have hx2 : x ∈ s2 := hr2 (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _)))
    rw [heq2 x hx2 hge, hfp2]
    exact hδ2 (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))

private theorem sPiece2Deriv_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt sPiece2Deriv (-(2 * Real.pi * rho_iso_real) / Y_ext c) c := by
  unfold sPiece2Deriv
  have h1 := ((hasDerivAt_const c (Y_iso_deriv a1_iso)).sub (Y_ext_deriv_hasDerivAt hc0 hc1)).const_mul rho_iso_real
  exact ((hasDerivAt_const c kap0_iso_real).sub h1).congr_deriv (by ring)

private theorem S_iso_deriv_continuousAt_lt_3_4 {c : ℝ} (hc1 : c < 3 / 4) :
    ContinuousAt S_iso_deriv c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hc_const : ContinuousAt (fun _ : ℝ => kap0_iso_real) c := continuousAt_const
    refine hc_const.congr ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    have hx_lt : x < a1_iso := hx
    unfold S_iso_deriv S_iso_deriv_left
    rw [if_pos (hx_lt.le.trans (by unfold a1_iso; norm_num)), if_pos hx_lt.le]
  · exact continuousAt_glue_at
      (Iio_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (3 / 1024 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (continuousAt_const (y := kap0_iso_real))
      (sPiece2Deriv_hasDerivAt (by unfold a1_iso; norm_num) (by unfold a1_iso; norm_num)).continuousAt
      (fun x _ hle => by
        unfold S_iso_deriv S_iso_deriv_left
        rw [if_pos (hle.trans (by unfold a1_iso; norm_num)), if_pos hle])
      (fun x hx hge => S_iso_deriv_eq_sPiece2Deriv hge hx.2.le)
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · refine (sPiece2Deriv_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact (S_iso_deriv_eq_sPiece2Deriv hx.1.le hx.2.le).symm
    · exact continuousAt_glue_at
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (sPiece2Deriv_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).continuousAt
        (Y_ext_deriv_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).continuousAt
        (fun x hx hle => S_iso_deriv_eq_sPiece2Deriv hx.1.le hle)
        (fun x hx hge => S_iso_deriv_eq_Y_ext_deriv_mid hge hx.2.le)
    · refine (Y_ext_deriv_hasDerivAt (by unfold a2_iso at hgt2; linarith)
        (by linarith)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact (S_iso_deriv_eq_Y_ext_deriv_mid hx.1.le hx.2.le).symm

theorem S_iso_deriv_continuous : Continuous S_iso_deriv := by
  rw [continuous_iff_continuousAt]
  intro c
  by_cases hc34 : c < 3 / 4
  · exact S_iso_deriv_continuousAt_lt_3_4 hc34
  · have h1mc : 1 - c < 3 / 4 := by linarith
    have hcomp : ContinuousAt (fun x => -S_iso_deriv (1 - x)) c :=
      ((S_iso_deriv_continuousAt_lt_3_4 h1mc).comp (continuous_const.sub continuous_id).continuousAt).neg
    have hfn : (fun x => -S_iso_deriv (1 - x)) = S_iso_deriv := by
      ext x; rw [S_iso_deriv_symm, neg_neg]
    rwa [hfn] at hcomp

theorem S_iso_deriv_continuousOn : ContinuousOn S_iso_deriv (Set.Icc 0 1) :=
  S_iso_deriv_continuous.continuousOn

private theorem S_iso_deriv_hasDerivAt_lt_3_4 {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 3 / 4) (hne1 : c ≠ a1_iso) (hne2 : c ≠ a2_iso) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hd2 : S_iso_deriv2 c = 0 := by
      unfold S_iso_deriv2 S_iso_deriv2_left
      rw [if_pos (by unfold a1_iso at hlt1; linarith), if_pos hlt1]
    rw [hd2]
    refine (hasDerivAt_const c kap0_iso_real).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc0 hlt1] with x hx
    unfold S_iso_deriv S_iso_deriv_left
    rw [if_pos (by unfold a1_iso at hx; linarith [hx.2]), if_pos hx.2.le]
  · exact absurd rfl hne1
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · have hd2 : S_iso_deriv2 c = -(2 * Real.pi * rho_iso_real) / Y_ext c := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        have hhalf : c ≤ 1 / 2 := by unfold a2_iso at hlt2; linarith
        rw [if_pos hhalf, if_neg (not_lt.mpr hgt1.le), if_pos hlt2, Y_iso_eq_Y_ext hgt1.le hhalf]
      rw [hd2]
      refine (sPiece2Deriv_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact S_iso_deriv_eq_sPiece2Deriv hx.1.le hx.2.le
    · exact absurd rfl hne2
    · have hd2 : S_iso_deriv2 c = -(2 * Real.pi) / Y_ext c := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        by_cases hhalf : c ≤ 1 / 2
        · rw [if_pos hhalf, if_neg (by unfold a1_iso a2_iso at *; linarith),
            if_neg (not_lt.mpr hgt2.le), Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hhalf]
        · rw [if_neg hhalf]
          have h1mc_gt2 : a2_iso < 1 - c := by unfold a2_iso; linarith
          have h1mc_half : 1 - c ≤ 1 / 2 := by linarith
          rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_lt.mpr h1mc_gt2.le),
            Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) h1mc_half,
            Y_ext_symm (by unfold a2_iso at hgt2; linarith) (by linarith)]
      rw [hd2]
      refine (Y_ext_deriv_hasDerivAt (by unfold a2_iso at hgt2; linarith)
        (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact S_iso_deriv_eq_Y_ext_deriv_mid hx.1.le hx.2.le

theorem S_iso_deriv_antitoneOn : AntitoneOn S_iso_deriv (Set.Icc 0 1) := by
  let K : Finset ℝ := {a1_iso, a2_iso, 1 - a2_iso, 1 - a1_iso}
  have hmono : MonotoneOn (-S_iso_deriv) (Set.Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset K S_iso_deriv_continuousOn.neg ?_
    intro c hc hcK
    simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hcK
    obtain ⟨hne1, hne2, hne3, hne4⟩ := hcK
    have hd : HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
      by_cases hc34 : c < 3 / 4
      · exact S_iso_deriv_hasDerivAt_lt_3_4 hc.1 hc34 hne1 hne2
      · have h1mc0 : 0 < 1 - c := by linarith [hc.2]
        have h1mc34 : 1 - c < 3 / 4 := by linarith
        have h1ne1 : 1 - c ≠ a1_iso := fun h => hne4 (by linarith)
        have h1ne2 : 1 - c ≠ a2_iso := fun h => hne3 (by linarith)
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
          ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
        have hcomp := (S_iso_deriv_hasDerivAt_lt_3_4 h1mc0 h1mc34 h1ne1 h1ne2).comp c hsub
        have hfn : (S_iso_deriv ∘ fun x => 1 - x) = -S_iso_deriv := by
          ext x; exact S_iso_deriv_symm x
        rw [hfn, S_iso_deriv2_symm c] at hcomp
        simpa using hcomp.neg
    refine ⟨-S_iso_deriv2 c, hd.neg, ?_⟩
    have hle0 : ∀ w : ℝ, S_iso_deriv2_left w ≤ 0 := by
      intro w
      unfold S_iso_deriv2_left
      split_ifs
      · exact le_rfl
      · have hrho : 0 < rho_iso_real := lt_trans zero_lt_one rho_iso_gt_one_aux
        have hpos : 0 < (2 * Real.pi * rho_iso_real) / Y_iso w := div_pos (by positivity) (Y_iso_pos w)
        rw [neg_div]; linarith
      · have hpos : 0 < (2 * Real.pi) / Y_iso w := div_pos (by positivity) (Y_iso_pos w)
        rw [neg_div]; linarith
    unfold S_iso_deriv2
    split_ifs <;> linarith [hle0 c, hle0 (1 - c)]
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  simp only [Pi.neg_apply] at h
  linarith

theorem S_iso_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) S_iso := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) S_iso_continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun c hc => (S_iso_hasDerivAt hc.1 hc.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(S_iso_hasDerivAt hx.1 hx.2).deriv, (S_iso_hasDerivAt hy.1 hy.2).deriv]
    exact S_iso_deriv_antitoneOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

theorem S_iso_strictMonoOn_left : StrictMonoOn S_iso (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (S_iso_continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_
  rw [interior_Icc]
  intro c hc
  rw [(S_iso_hasDerivAt hc.1 (by linarith [hc.2])).deriv]
  have hpos_mid : ∀ x : ℝ, a2_iso ≤ x → x < 1 / 2 → 0 < S_iso_deriv x := by
    intro x hx0 hx1
    rw [S_iso_deriv_eq_Y_ext_deriv_mid hx0 (by linarith)]
    unfold Y_ext_deriv
    have he_pos : 0 < e_ext x := by
      rw [← e_ext_half]
      exact e_ext_strictAntiOn ⟨by unfold a2_iso at hx0; linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hx1
    positivity
  by_cases hc2 : a2_iso ≤ c
  · exact hpos_mid c hc2 hc.2
  · exact lt_of_lt_of_le (hpos_mid a2_iso le_rfl (by unfold a2_iso; norm_num))
      (S_iso_deriv_antitoneOn ⟨hc.1.le, by linarith [hc.2]⟩
        ⟨by unfold a2_iso; norm_num, by unfold a2_iso; norm_num⟩ (le_of_not_ge hc2))

theorem S_iso_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ S_iso c := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_zero]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hc0, hhalf⟩ hc0
  · rw [← S_iso_symm c, ← S_iso_zero]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨le_rfl, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)

theorem S_iso_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < S_iso c := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_zero]
    exact S_iso_strictMonoOn_left ⟨le_rfl, by norm_num⟩ ⟨hc0.le, hhalf⟩ hc0
  · rw [← S_iso_symm c, ← S_iso_zero]
    exact S_iso_strictMonoOn_left ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem S_iso_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : S_iso c ≤ 1 := by
  rw [← S_iso_half]
  by_cases hhalf : c ≤ 1 / 2
  · exact S_iso_strictMonoOn_left.monotoneOn ⟨hc0, hhalf⟩ ⟨by norm_num, le_rfl⟩ hhalf
  · rw [← S_iso_symm c]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by norm_num, le_rfl⟩ (by linarith)

theorem S_iso_antitoneOn_right : AntitoneOn S_iso (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [← S_iso_symm x, ← S_iso_symm y]
  exact S_iso_strictMonoOn_left.monotoneOn
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

theorem S_iso_sub_le_kap0_mul {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    S_iso b - S_iso a ≤ kap0_iso_real * (b - a) := by
  let g : ℝ → ℝ := fun x => kap0_iso_real * x - S_iso x
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).sub
      (S_iso_continuousOn.mono (Set.Icc_subset_Icc ha0 hb1))
  have hd0 : S_iso_deriv 0 = kap0_iso_real := by
    unfold S_iso_deriv S_iso_deriv_left
    rw [if_pos (by norm_num), if_pos (by unfold a1_iso; norm_num)]
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab hg_cont (fun x hx _ => by
    refine ⟨kap0_iso_real - S_iso_deriv x, ?_, ?_⟩
    · exact (((hasDerivAt_id x).const_mul kap0_iso_real).congr_deriv (by ring)).sub
        (S_iso_hasDerivAt (lt_of_le_of_lt ha0 hx.1) (lt_of_lt_of_le hx.2 hb1))
    · rw [← hd0]
      exact sub_nonneg.mpr (S_iso_deriv_antitoneOn ⟨le_rfl, by norm_num⟩
        ⟨(lt_of_le_of_lt ha0 hx.1).le, (lt_of_lt_of_le hx.2 hb1).le⟩
        (lt_of_le_of_lt ha0 hx.1).le))
  dsimp only [g] at hle
  linarith

theorem S_iso_le_kap0_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    S_iso c ≤ kap0_iso_real * c := by
  have h := S_iso_sub_le_kap0_mul le_rfl hc0 hc1
  rw [S_iso_zero] at h
  linarith

/-! ## Evaluator Soundness: `SValDerivPt_sound` & `SD2Encl_sound` -/

private theorem cA1_exact : cA1.ok = true ∧ cA1.R = 0 ∧ cA1.mid = a1_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA1 (by decide +kernel))).symm

private theorem cA2_exact : cA2.ok = true ∧ cA2.R = 0 ∧ cA2.mid = a2_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA2 (by decide +kernel))).symm

private theorem half_exact_R : B.half.ok = true ∧ B.half.R = 0 ∧ B.half.mid = 1 / 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_half (by decide +kernel))).symm

private def sResLeft (p : B) (yp : B × B) : B × B :=
  bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
    (bsel (B.exactEq p B.half) (B.one, B.zero)
      (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
        (bsel (B.le cA2 p) yp
          (B.sub (B.mul fastKap0Iso p)
             (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
           B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))

private theorem Bmem_fastKap0Iso : Bmem fastKap0Iso kap0_iso_real :=
  fastKap0Iso_eq.symm ▸ Bmem_kap0Iso

private theorem Bmem_fastRhoIso : Bmem fastRhoIso rho_iso_real :=
  fastRhoIso_eq.symm ▸ Bmem_rhoIso

private theorem Bmem_fastCY1 : Bmem fastCY1 (Y_iso a1_iso) :=
  fastCY1_eq.symm ▸ Bmem_cY1

private theorem Bmem_fastCY1p : Bmem fastCY1p (Y_iso_deriv a1_iso) :=
  fastCY1p_eq.symm ▸ Bmem_cY1p

private theorem Bmem_fastPi : Bmem B.fastPi Real.pi :=
  B.fastPi_eq.symm ▸ Bmem_pi

private theorem sResLeft_sound {p : B} {w : ℝ}
    (hp_ok : p.ok = true) (hp_R : p.R = 0) (hp : Bmem p w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    let res := sResLeft p (YValDerivLeft p)
    Bmem res.1 (S_iso_left w) ∧ Bmem res.2 (S_iso_deriv_left w) := by
  have _ := hw0
  generalize hyp_def : YValDerivLeft p = yp
  unfold sResLeft
  cases heq0 : B.exactEq p B.zero
  · rw [bsel_false]
    cases heqH : B.exactEq p B.half
    · rw [bsel_false]
      cases hle1 : B.le p cA1
      · rw [bsel_false]
        have hw_gt1 : a1_iso < w :=
          le_false_of_rad_zero hp_ok cA1_exact.1 hp_R cA1_exact.2.1 hp Bmem_cA1 hle1
        have hyp_sound := YValDerivLeft_sound hp hw_gt1.le hw1
        rw [hyp_def] at hyp_sound
        cases hle2 : B.le cA2 p
        · rw [bsel_false]
          have hw_lt2 : w < a2_iso :=
            le_false_of_rad_zero cA2_exact.1 hp_ok cA2_exact.2.1 hp_R Bmem_cA2 hp hle2
          have hsv : S_iso_left w =
              kap0_iso_real * w - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (w - a1_iso) - Y_iso w) := by
            unfold S_iso_left; rw [if_neg (not_le.mpr hw_gt1), if_pos hw_lt2.le]
          have hsd : S_iso_deriv_left w =
              kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv w) := by
            unfold S_iso_deriv_left; rw [if_neg (not_le.mpr hw_gt1), if_pos hw_lt2.le]
          rw [hsv, hsd]
          exact ⟨Bmem_sub (Bmem_mul Bmem_fastKap0Iso hp)
              (Bmem_mul Bmem_fastRhoIso
                (Bmem_sub (Bmem_add Bmem_fastCY1 (Bmem_mul Bmem_fastCY1p (Bmem_sub hp Bmem_cA1))) hyp_sound.1)),
            Bmem_sub Bmem_fastKap0Iso (Bmem_mul Bmem_fastRhoIso (Bmem_sub Bmem_fastCY1p hyp_sound.2))⟩
        · rw [bsel_true]
          have hw_ge2 : a2_iso ≤ w := B.le_sound hle2 Bmem_cA2 hp
          have hsv : S_iso_left w = Y_iso w := by
            have h := S_iso_eq_Y_ext_mid hw_ge2 (by linarith)
            unfold S_iso at h; rw [if_pos hw1] at h
            exact h.trans (Y_iso_eq_Y_ext hw_gt1.le hw1).symm
          have hsd : S_iso_deriv_left w = Y_iso_deriv w := by
            have h := S_iso_deriv_eq_Y_ext_deriv_mid hw_ge2 (by linarith)
            unfold S_iso_deriv at h; rw [if_pos hw1] at h
            exact h.trans (Y_iso_deriv_eq_Y_ext_deriv hw_gt1.le hw1).symm
          rw [hsv, hsd]
          exact hyp_sound
      · rw [bsel_true]
        have hw_le1 : w ≤ a1_iso := B.le_sound hle1 hp Bmem_cA1
        have hsv : S_iso_left w = kap0_iso_real * w := by unfold S_iso_left; rw [if_pos hw_le1]
        have hsd : S_iso_deriv_left w = kap0_iso_real := by unfold S_iso_deriv_left; rw [if_pos hw_le1]
        rw [hsv, hsd]
        exact ⟨Bmem_mul Bmem_fastKap0Iso hp, Bmem_fastKap0Iso⟩
    · rw [bsel_true]
      have hw_eq : w = 1 / 2 := B.exactEq_sound heqH hp Bmem_half
      rw [hw_eq]
      have hsv : S_iso_left (1 / 2) = 1 := by
        unfold S_iso_left
        rw [if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num)]
        exact Y_iso_half
      have hsd : S_iso_deriv_left (1 / 2) = 0 := by
        unfold S_iso_deriv_left
        rw [if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num), Y_iso_deriv_half]
      rw [hsv, hsd]
      exact ⟨Bmem_one, Bmem_zero⟩
  · rw [bsel_true]
    have hw_eq : w = 0 := B.exactEq_sound heq0 hp Bmem_zero
    rw [hw_eq]
    have hsv : S_iso_left 0 = 0 := by
      unfold S_iso_left; rw [if_pos (by unfold a1_iso; norm_num), mul_zero]
    have hsd : S_iso_deriv_left 0 = kap0_iso_real := by
      unfold S_iso_deriv_left; rw [if_pos (by unfold a1_iso; norm_num)]
    rw [hsv, hsd]
    exact ⟨Bmem_zero, Bmem_fastKap0Iso⟩

private theorem SValDerivExactPt_eq (p0 : B) :
    SValDerivExactPt p0 =
      let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft := sResLeft p (YValDerivLeft p)
      let sv := resLeft.1
      let sdv := bsel isRight (B.neg resLeft.2) resLeft.2
      (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩) := rfl

private theorem Bmem_and_ok (b : B) (okPt : Bool) {x : ℝ} (h : okPt = true → Bmem b x) :
    Bmem ⟨b.M, b.R, band okPt b.ok⟩ x := by
  intro hok
  obtain ⟨hokPt, hb_ok⟩ := band_eq_true_iff.mp hok
  exact h hokPt hb_ok

private theorem SValDerivExactPt_sound {p0 : B} {x : ℝ} (hx : Bmem p0 x) :
    let (vB, dB) := SValDerivExactPt p0
    Bmem vB (S_iso x) ∧ Bmem dB (S_iso_deriv x) := by
  rw [SValDerivExactPt_eq]
  dsimp only []
  have hmain : band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one))) = true →
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft := sResLeft p (YValDerivLeft p)
      Bmem resLeft.1 (S_iso x) ∧
      Bmem (bsel isRight (B.neg resLeft.2) resLeft.2) (S_iso_deriv x) := by
    intro hokPt
    obtain ⟨hp0_ok, h1⟩ := band_eq_true_iff.mp hokPt
    obtain ⟨hbeqR, h2⟩ := band_eq_true_iff.mp h1
    obtain ⟨hnn, hle1⟩ := band_eq_true_iff.mp h2
    have hp0_R : p0.R = 0 := Nat.eq_of_beq_eq_true hbeqR
    have hx0 : 0 ≤ x := B.nonneg_sound hnn hx
    have hx1 : x ≤ 1 := B.le_sound hle1 hx Bmem_one
    dsimp only []
    cases hisR : B.lt B.half p0
    · simp only [bsel_false]
      have hx_half : x ≤ 1 / 2 :=
        lt_false_of_rad_zero half_exact_R.1 hp0_ok half_exact_R.2.1 hp0_R Bmem_half hx hisR
      have hsv : S_iso x = S_iso_left x := by unfold S_iso; rw [if_pos hx_half]
      have hsd : S_iso_deriv x = S_iso_deriv_left x := by unfold S_iso_deriv; rw [if_pos hx_half]
      rw [hsv, hsd]
      exact sResLeft_sound hp0_ok hp0_R hx hx0 hx_half
    · simp only [bsel_true]
      have hx_gt : 1 / 2 < x := B.lt_sound hisR Bmem_half hx
      obtain ⟨hsub_ok, hsub_R⟩ := sub_one_rad_zero hp0_ok hp0_R hx hx1
      have hres := sResLeft_sound hsub_ok hsub_R (Bmem_sub Bmem_one hx) (by linarith) (by linarith)
      have hsv : S_iso x = S_iso_left (1 - x) := by unfold S_iso; rw [if_neg (not_le.mpr hx_gt)]
      have hsd : S_iso_deriv x = -S_iso_deriv_left (1 - x) := by
        unfold S_iso_deriv; rw [if_neg (not_le.mpr hx_gt)]
      rw [hsv, hsd]
      exact ⟨hres.1, Bmem_neg hres.2⟩
  exact ⟨Bmem_and_ok _ _ (fun h => (hmain h).1), Bmem_and_ok _ _ (fun h => (hmain h).2)⟩

private theorem SValDerivExactPt_ok_false {p0 : B} (h : p0.ok = false) :
    (SValDerivExactPt p0).1.ok = false ∧ (SValDerivExactPt p0).2.ok = false := by
  rw [SValDerivExactPt_eq, h]
  exact ⟨rfl, rfl⟩

private theorem SValDerivPt_eq (cB : B) :
    SValDerivPt cB =
      bsel (B.exactEq cB.lower01 cB.upper01) (SValDerivExactPt cB.lower01)
        (let pl := SValDerivExactPt cB.lower01
         let ph := SValDerivExactPt cB.upper01
         let lo := B.min pl.1 ph.1
         let hi := bsel (band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)) B.one (B.max pl.1 ph.1)
         (B.hull lo hi, B.hull ph.2 pl.2)) := rfl

private theorem band_true_left (b : Bool) : band true b = b := by
  cases b <;> rfl

theorem SValDerivPt_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let (vB, dB) := SValDerivPt cB
    Bmem vB (S_iso c) ∧ Bmem dB (S_iso_deriv c) := by
  dsimp only []
  rw [SValDerivPt_eq]
  cases hc_ok : cB.ok
  · have hcl_ok : cB.lower01.ok = false := hc_ok
    obtain ⟨hpl1, hpl2⟩ := SValDerivExactPt_ok_false hcl_ok
    cases B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : (SValDerivExactPt cB.lower01).1.ok = true :=
          (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).1
        rw [hpl1] at h1; cases h1
      · have h2 : (SValDerivExactPt cB.lower01).2.ok = true :=
          (band_eq_true_iff.mp h).2
        rw [hpl2] at h2; cases h2
    · rw [bsel_true]
      exact ⟨fun h => (by rw [hpl1] at h; cases h), fun h => (by rw [hpl2] at h; cases h)⟩
  · obtain ⟨hcl_ok_eq, hch_ok_eq, _, _, hcl0, hcl_le, hch_ge, hch1⟩ :=
      B.lower01_upper01_spec (hc hc_ok) hc0 hc1
    have hcl_ok : cB.lower01.ok = true := hcl_ok_eq.trans hc_ok
    have hch_ok : cB.upper01.ok = true := hch_ok_eq.trans hc_ok
    have hcl_R : cB.lower01.R = 0 := rfl
    have hch_R : cB.upper01.R = 0 :=
      congrArg B.R (rfl : cB.upper01 = ⟨Nat.add B.cO (B.natMin B.cS (B.hiNat cB)), 0, cB.ok⟩)
    have hpl := SValDerivExactPt_sound (p0 := cB.lower01) Bmem_mid_of_rad_zero
    have hph := SValDerivExactPt_sound (p0 := cB.upper01) Bmem_mid_of_rad_zero
    cases heq : B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      have hpl1 : Bmem (SValDerivExactPt cB.lower01).1 (S_iso cB.lower01.mid) := hpl.1
      have hpl2 : Bmem (SValDerivExactPt cB.lower01).2 (S_iso_deriv cB.lower01.mid) := hpl.2
      have hph1 : Bmem (SValDerivExactPt cB.upper01).1 (S_iso cB.upper01.mid) := hph.1
      have hph2 : Bmem (SValDerivExactPt cB.upper01).2 (S_iso_deriv cB.upper01.mid) := hph.2
      refine ⟨?_, ?_⟩
      · have hlo_mem := Bmem_min hpl1 hph1
        have hlo_le : min (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) ≤ S_iso c :=
          S_iso_concaveOn.min_le_of_mem_Icc ⟨hcl0, by linarith⟩ ⟨by linarith, hch1⟩ ⟨hcl_le, hch_ge⟩
        cases hstrad : band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)
        · rw [bsel_false]
          have hhi_le : S_iso c ≤ max (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) := by
            cases hlt1 : B.lt cB.lower01 B.half
            · have hge_half : 1 / 2 ≤ cB.lower01.mid :=
                lt_false_of_rad_zero hcl_ok half_exact_R.1 hcl_R half_exact_R.2.1
                  Bmem_mid_of_rad_zero Bmem_half hlt1
              exact (S_iso_antitoneOn_right ⟨hge_half, by linarith⟩ ⟨by linarith, hc1⟩ hcl_le).trans
                (le_max_left _ _)
            · rw [hlt1, band_true_left] at hstrad
              have hle_half : cB.upper01.mid ≤ 1 / 2 :=
                lt_false_of_rad_zero half_exact_R.1 hch_ok half_exact_R.2.1 hch_R
                  Bmem_half Bmem_mid_of_rad_zero hstrad
              exact (S_iso_strictMonoOn_left.monotoneOn ⟨hc0, by linarith⟩ ⟨by linarith, hle_half⟩ hch_ge).trans
                (le_max_right _ _)
          exact Bmem_hull hlo_mem (Bmem_max hpl1 hph1)
            ⟨(min_le_left _ _).trans hlo_le, hhi_le.trans (le_max_right _ _)⟩
        · rw [bsel_true]
          exact Bmem_hull hlo_mem Bmem_one
            ⟨(min_le_left _ _).trans hlo_le, (S_iso_le_one hc0 hc1).trans (le_max_right _ _)⟩
      · exact Bmem_hull hph2 hpl2
          ⟨(min_le_left _ _).trans (S_iso_deriv_antitoneOn ⟨hc0, hc1⟩ ⟨by linarith, hch1⟩ hch_ge),
           (S_iso_deriv_antitoneOn ⟨hcl0, by linarith⟩ ⟨hc0, hc1⟩ hcl_le).trans (le_max_right _ _)⟩
    · rw [bsel_true]
      have heqm : cB.lower01.mid = cB.upper01.mid :=
        B.exactEq_sound heq Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hce : c = cB.lower01.mid := by linarith
      rw [hce]
      exact hpl

theorem Bmem_SValPt {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Bmem (SValPt cB) (S_iso c) :=
  (SValDerivPt_sound hc hc0 hc1).1

theorem Bmem_SDerivPt {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Bmem (SDerivPt cB) (S_iso_deriv c) :=
  (SValDerivPt_sound hc hc0 hc1).2

/-- `SD2Encl` encloses `S_iso_deriv2 u` for every non-knot `u ∈ [uLo, uHi] ⊆ [0, 1]`. -/
def IsIsoKnot (u : ℝ) : Prop :=
  u = a1_iso ∨ u = a2_iso ∨ u = 1 - a2_iso ∨ u = 1 - a1_iso

theorem S_iso_deriv_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hknot : ¬IsIsoKnot c) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
  have hne1 : c ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : c ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : c ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : c ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  by_cases hc34 : c < 3 / 4
  · exact S_iso_deriv_hasDerivAt_lt_3_4 hc0 hc34 hne1 hne2
  · have h1mc0 : 0 < 1 - c := by linarith
    have h1mc34 : 1 - c < 3 / 4 := by linarith
    have h1ne1 : 1 - c ≠ a1_iso := fun h => hne4 (by linarith)
    have h1ne2 : 1 - c ≠ a2_iso := fun h => hne3 (by linarith)
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
      ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
    have hcomp := (S_iso_deriv_hasDerivAt_lt_3_4 h1mc0 h1mc34 h1ne1 h1ne2).comp c hsub
    have hfn : (S_iso_deriv ∘ fun x => 1 - x) = -S_iso_deriv := by
      ext x; exact S_iso_deriv_symm x
    rw [hfn, S_iso_deriv2_symm c] at hcomp
    simpa using hcomp.neg

private theorem mk_M_raw (M R : Nat) (k : Bool) : (B.mk M R k).M = M := rfl
private theorem mk_R_raw (M R : Nat) (k : Bool) : (B.mk M R k).R = R := rfl
private theorem mk_ok_raw (M R : Nat) (k : Bool) : (B.mk M R k).ok = k := rfl

private theorem lower01_eq_mk (a : B) :
    a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok := rfl

private theorem upper01_eq_mk (a : B) :
    a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok := rfl

private theorem lower01_ok (a : B) : (a.lower01).ok = a.ok :=
  (congrArg B.ok (lower01_eq_mk a)).trans (mk_ok_raw _ _ _)

private theorem upper01_ok (a : B) : (a.upper01).ok = a.ok :=
  (congrArg B.ok (upper01_eq_mk a)).trans (mk_ok_raw _ _ _)

private theorem lower01_R (a : B) : (a.lower01).R = 0 :=
  (congrArg B.R (lower01_eq_mk a)).trans (mk_R_raw _ _ _)

private theorem upper01_R (a : B) : (a.upper01).R = 0 :=
  (congrArg B.R (upper01_eq_mk a)).trans (mk_R_raw _ _ _)

private theorem lower01_M_raw (a : B) :
    (a.lower01).M = Nat.add B.cO (B.natMin B.cS (B.loNat a)) :=
  (congrArg B.M (lower01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem upper01_M_raw (a : B) :
    (a.upper01).M = Nat.add B.cO (B.natMin B.cS (B.hiNat a)) :=
  (congrArg B.M (upper01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem natMin_eq_right_of_le {x y : ℕ} (h : y ≤ x) : B.natMin x y = y := by
  unfold B.natMin
  cases hb : Nat.blt x y
  · rfl
  · exfalso; exact Nat.not_lt_of_ge h (Eq.mp Nat.blt_eq hb)

private theorem lower01_mid_eq_lbOf {a : B} (h0 : 0 ≤ a.lbOf) (h1 : a.lbOf ≤ 1) :
    (a.lower01).mid = a.lbOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := lower01_M_raw a
  unfold B.loNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.lbOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n + a.R ≤ a.M := by
    have hR : (cO_n : ℝ) + a.R ≤ a.M := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : a.M - (cO_n + a.R) ≤ cS_n := by
    have hR : ((a.M - (cO_n + a.R) : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem upper01_mid_eq_ubOf {a : B} (h0 : 0 ≤ a.ubOf) (h1 : a.ubOf ≤ 1) :
    (a.upper01).mid = a.ubOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := upper01_M_raw a
  unfold B.hiNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.ubOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n ≤ a.M + a.R := by
    have hR : (cO_n : ℝ) ≤ (a.M : ℝ) + a.R := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : (a.M + a.R) - cO_n ≤ cS_n := by
    have hR : (((a.M + a.R) - cO_n : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem lt_true_of_rad_zero {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0) (hlt : a.mid < b.mid) :
    B.lt a b = true := by
  unfold B.mid at hlt
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hM : (a.M : ℝ) < b.M := by linarith [(div_lt_div_iff_of_pos_right hS).mp hlt]
  have hMnat : a.M < b.M := (Nat.cast_lt (α := ℝ)).mp hM
  unfold B.lt
  rw [ha_ok, hb_ok, ha_R, hb_R]
  simp only [band, Nat.add_eq, Nat.add_zero]
  rw [Nat.blt_eq.mpr hMnat]

private theorem sd2_wPair_spec {ul uh : B} {u : ℝ}
    (hul_ok : ul.ok = true) (huh_ok : uh.ok = true)
    (hul_R : ul.R = 0) (huh_R : uh.R = 0)
    (hul0 : 0 ≤ ul.mid) (hul_u : ul.mid ≤ u) (hu_uh : u ≤ uh.mid) (huh1 : uh.mid ≤ 1) :
    let wPair :=
      bsel (B.le uh B.half) (ul, uh)
        (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
          ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
    let w := if u ≤ 1 / 2 then u else 1 - u
    wPair.1.ok = true ∧ wPair.2.ok = true ∧ wPair.1.R = 0 ∧ wPair.2.R = 0 ∧
    0 ≤ wPair.1.mid ∧ wPair.1.mid ≤ w ∧ w ≤ wPair.2.mid ∧ wPair.2.mid ≤ 1 / 2 := by
  dsimp only []
  cases hle1 : B.le uh B.half
  · rw [bsel_false]
    obtain ⟨h1uh_ok, h1uh_R⟩ := sub_one_rad_zero huh_ok huh_R Bmem_mid_of_rad_zero huh1
    have h1uh_mid : (B.sub B.one uh).mid = 1 - uh.mid :=
      (eq_mid_of_Bin_rad_zero h1uh_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1uh_ok)).symm
    obtain ⟨h1uh_lo_ok_eq, _, _, _, h1uh_lo0, h1uh_lo_le, _, _⟩ :=
      B.lower01_upper01_spec (Bmem_sub Bmem_one Bmem_mid_of_rad_zero h1uh_ok)
        (by linarith) (by linarith)
    have h1uh_lo_ok : (B.sub B.one uh).lower01.ok = true := h1uh_lo_ok_eq.trans h1uh_ok
    cases hle2 : B.le B.half ul
    · rw [bsel_false]
      have hmin_mem := Bmem_min (a := ul) (b := (B.sub B.one uh).lower01)
        Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hmin_ok : (B.min ul (B.sub B.one uh).lower01).ok = true := by
        change band ul.ok (B.sub B.one uh).lower01.ok = true
        rw [hul_ok, h1uh_lo_ok]; rfl
      have hmin_ge0 : 0 ≤ min ul.mid (B.sub B.one uh).lower01.mid := le_min hul0 h1uh_lo0
      have hmin_le_w : min ul.mid (B.sub B.one uh).lower01.mid ≤ (if u ≤ 1 / 2 then u else 1 - u) := by
        split_ifs with hu_half
        · exact (min_le_left _ _).trans hul_u
        · exact (min_le_right _ _).trans (h1uh_lo_le.trans (by linarith))
      have hw_le_half : (if u ≤ 1 / 2 then u else 1 - u) ≤ 1 / 2 := by
        split_ifs with hu_half <;> linarith
      obtain ⟨hwLo_ok_eq, _, _, _, hwLo0, hwLo_le, _, _⟩ :=
        B.lower01_upper01_spec (hmin_mem hmin_ok) hmin_ge0 (hmin_le_w.trans (by linarith))
      exact ⟨hwLo_ok_eq.trans hmin_ok, half_exact_R.1, rfl, half_exact_R.2.1,
        hwLo0, hwLo_le.trans hmin_le_w, hw_le_half.trans half_exact_R.2.2.symm.le,
        half_exact_R.2.2.le⟩
    · rw [bsel_true]
      have hul_ge_half : 1 / 2 ≤ ul.mid :=
        B.le_sound hle2 Bmem_half Bmem_mid_of_rad_zero
      obtain ⟨h1ul_ok, h1ul_R⟩ :=
        sub_one_rad_zero hul_ok hul_R Bmem_mid_of_rad_zero (hu_uh.trans huh1 |>.trans' hul_u)
      have h1ul_mid : (B.sub B.one ul).mid = 1 - ul.mid :=
        (eq_mid_of_Bin_rad_zero h1ul_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1ul_ok)).symm
      have h1ul_rad : (B.sub B.one ul).rad = 0 := by unfold B.rad; rw [h1ul_R]; simp
      have h1ul_ub : (B.sub B.one ul).ubOf = 1 - ul.mid := by
        unfold B.ubOf; rw [h1ul_mid, h1ul_rad, add_zero]
      have hwHi_mid : (B.sub B.one ul).upper01.mid = 1 - ul.mid := by
        rw [upper01_mid_eq_ubOf (by rw [h1ul_ub]; linarith) (by rw [h1ul_ub]; linarith), h1ul_ub]
      have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = 1 - u := by
        split_ifs with hu_half <;> linarith
      rw [hw_eq]
      have h1ul_hi_ok : (B.sub B.one ul).upper01.ok = true := (upper01_ok _).trans h1ul_ok
      exact ⟨h1uh_lo_ok, h1ul_hi_ok, lower01_R _, upper01_R _, h1uh_lo0,
        h1uh_lo_le.trans (by linarith), by rw [hwHi_mid]; linarith, by rw [hwHi_mid]; linarith⟩
  · rw [bsel_true]
    have huh_half : uh.mid ≤ 1 / 2 := B.le_sound hle1 Bmem_mid_of_rad_zero Bmem_half
    have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = u := if_pos (hu_uh.trans huh_half)
    rw [hw_eq]
    exact ⟨hul_ok, huh_ok, hul_R, huh_R, hul0, hul_u, hu_uh, huh_half⟩

private theorem sd2_piece2_bounds {wLo wHi : B}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hw_ord : wLo.mid ≤ wHi.mid)
    (hguard : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true) :
    let pLo := (B.max wLo cA1).lower01
    let pHi := (B.min wHi cA2).upper01
    pLo.ok = true ∧ pHi.ok = true ∧ pLo.R = 0 ∧ pHi.R = 0 ∧
    pLo.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 ∧
    pHi.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 ∧
    1 / 256 - 2 / 2 ^ 96 ≤ pLo.mid ∧ pLo.mid ≤ 1 / 4 + 2 / 2 ^ 96 ∧
    1 / 256 - 2 / 2 ^ 96 ≤ pHi.mid ∧ pHi.mid ≤ 1 / 4 + 2 / 2 ^ 96 ∧
    (YValLeft pLo).ok = true ∧ B.invV (YValLeft pLo) = true ∧
    (YValLeft pHi).ok = true ∧ B.invV (YValLeft pHi) = true := by
  have _ := hw_ord
  have hw_dom : wLo.mid ≤ a2_iso ∧ a1_iso ≤ wHi.mid := by
    rcases bor_eq_true_iff.mp hguard with h1 | h2
    · obtain ⟨hlt1, hlt2⟩ := band_eq_true_iff.mp h1
      exact ⟨(B.lt_sound hlt1 Bmem_mid_of_rad_zero Bmem_cA2).le,
             (B.lt_sound hlt2 Bmem_cA1 Bmem_mid_of_rad_zero).le⟩
    · obtain ⟨heqW, hborA⟩ := band_eq_true_iff.mp h2
      have heq_mid : wLo.mid = wHi.mid :=
        B.exactEq_sound heqW Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      rcases bor_eq_true_iff.mp hborA with heq1 | heq2
      · have hm : wLo.mid = a1_iso := B.exactEq_sound heq1 Bmem_mid_of_rad_zero Bmem_cA1
        exact ⟨by unfold a1_iso a2_iso at *; linarith, by linarith⟩
      · have hm : wLo.mid = a2_iso := B.exactEq_sound heq2 Bmem_mid_of_rad_zero Bmem_cA2
        exact ⟨by linarith, by unfold a1_iso a2_iso at *; linarith⟩
  obtain ⟨hmax_ok, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA1_exact.2.1
  rw [hwLo_ok, cA1_exact.1] at hmax_ok
  rw [cA1_exact.2.2] at hmax_mid
  simp only [band] at hmax_ok
  obtain ⟨hmin_ok, hmin_R, hmin_mid⟩ := B_min_rad_zero hwHi_R cA2_exact.2.1
  rw [hwHi_ok, cA2_exact.1] at hmin_ok
  rw [cA2_exact.2.2] at hmin_mid
  simp only [band] at hmin_ok
  have hmax_rad : (B.max wLo cA1).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmax_R]; norm_num
  have hmin_rad : (B.min wHi cA2).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmin_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha1 : a1_iso = 1 / 256 := rfl
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a1_iso ≤ max wLo.mid a1_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a1_iso ≤ a2_iso := max_le hw_dom.1 (by linarith)
  have hmin_lo : a1_iso ≤ min wHi.mid a2_iso := le_min hw_dom.2 (by linarith)
  have hmin_hi : min wHi.mid a2_iso ≤ a2_iso := min_le_right _ _
  have hpLo_mid : (B.max wLo cA1).lower01.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA1).lbOf = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith) (by rw [hlb]; linarith), hlb]
  have hpHi_mid : (B.min wHi cA2).upper01.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
    have hub : (B.min wHi cA2).ubOf = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
      unfold B.ubOf; rw [hmin_mid, hmin_rad]
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith) (by rw [hub]; linarith), hub]
  have hpLo_lo : 1 / 256 - 2 / 2 ^ 96 ≤ (B.max wLo cA1).lower01.mid := by
    rw [hpLo_mid]; linarith
  have hpLo_hi : (B.max wLo cA1).lower01.mid ≤ 1 / 4 + 2 / 2 ^ 96 := by
    rw [hpLo_mid]; linarith
  have hpHi_lo : 1 / 256 - 2 / 2 ^ 96 ≤ (B.min wHi cA2).upper01.mid := by
    rw [hpHi_mid]; linarith
  have hpHi_hi : (B.min wHi cA2).upper01.mid ≤ 1 / 4 + 2 / 2 ^ 96 := by
    rw [hpHi_mid]; linarith
  have hpLo_ok : (B.max wLo cA1).lower01.ok = true := (lower01_ok _).trans hmax_ok
  have hpHi_ok : (B.min wHi cA2).upper01.ok = true := (upper01_ok _).trans hmin_ok
  obtain ⟨hyLo_ok, hyLo_inv⟩ :=
    YValLeft_ok_invV_near_collar hpLo_ok (lower01_R _) hpLo_lo hpLo_hi
  obtain ⟨hyHi_ok, hyHi_inv⟩ :=
    YValLeft_ok_invV_near_collar hpHi_ok (upper01_R _) hpHi_lo hpHi_hi
  exact ⟨hpLo_ok, hpHi_ok, lower01_R _, upper01_R _, hpLo_mid, hpHi_mid,
    hpLo_lo, hpLo_hi, hpHi_lo, hpHi_hi, hyLo_ok, hyLo_inv, hyHi_ok, hyHi_inv⟩

private theorem bor_true_left (b : Bool) : bor true b = true := rfl

private theorem B_neg_ok (a : B) : (B.neg a).ok = a.ok := rfl

private theorem B_hull_ok (a b : B) : (B.hull a b).ok = band a.ok b.ok := rfl

private theorem mergeB_ok_of_right {cur nxt : B} (h : nxt.ok = true) :
    (mergeB cur nxt).ok = true := by
  unfold mergeB
  cases hcur : cur.ok
  · exact h
  · rw [bsel_true, B_hull_ok, hcur, h]; rfl

private theorem twoPiRho_ok : (B.mul (B.mul B.two B.fastPi) fastRhoIso).ok = true := by
  decide +kernel

private theorem le_ok_left_right {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true := by
  unfold B.le at h
  exact band_eq_true_iff.mp (band_eq_true_iff.mp h).1

private def sd2Acc1 (wLo wHi : B) : B :=
  bsel (bor (B.lt wLo cA1) (band (B.exactEq wLo wHi) (B.exactEq wLo cA1)))
    (mergeB ⟨0, 0, false⟩ B.zero)
    ⟨0, 0, false⟩

private def sd2Nxt2 (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA1).lower01
  let pHi := (B.min wHi cA2).upper01
  let yLo := YValLeft pLo
  let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeft pHi)
  let twoPiRho := B.mul (B.mul B.two B.fastPi) fastRhoIso
  B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))

private theorem sd2Nxt2_eq (wLo wHi : B) :
    sd2Nxt2 wLo wHi =
      B.hull
        (B.neg (B.div (B.mul (B.mul B.two B.fastPi) fastRhoIso) (YValLeft (B.max wLo cA1).lower01)))
        (B.neg (B.div (B.mul (B.mul B.two B.fastPi) fastRhoIso)
          (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
            (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)))) := rfl

private def sd2Acc2 (wLo wHi : B) : B :=
  bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
            (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))
    (mergeB (sd2Acc1 wLo wHi) (sd2Nxt2 wLo wHi))
    (sd2Acc1 wLo wHi)

private def sd2Nxt3 (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA2).lower01
  let pHi := wHi.upper01
  let yLo := YValLeft pLo
  let yHi :=
    bsel (B.exactEq pHi B.half) B.one
      (bsel (B.exactEq pLo pHi) yLo (YValLeft pHi))
  let twoPi := B.mul B.two B.fastPi
  B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))

private theorem sd2Nxt3_eq (wLo wHi : B) :
    sd2Nxt3 wLo wHi =
      B.hull
        (B.neg (B.div (B.mul B.two B.fastPi) (YValLeft (B.max wLo cA2).lower01)))
        (B.neg (B.div (B.mul B.two B.fastPi)
          (bsel (B.exactEq wHi.upper01 B.half) B.one
            (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
              (YValLeft (B.max wLo cA2).lower01) (YValLeft wHi.upper01))))) := rfl

private def sd2Acc3 (wLo wHi : B) : B :=
  bsel (bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2)))
    (mergeB (sd2Acc2 wLo wHi) (sd2Nxt3 wLo wHi))
    (sd2Acc2 wLo wHi)

private theorem SD2Encl_eq (uLo uHi : B) :
    SD2Encl uLo uHi =
      let ul := uLo.lower01
      let uh := uHi.upper01
      let wPair :=
        bsel (B.le uh B.half) (ul, uh)
          (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
            ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
      let acc3 := sd2Acc3 wPair.1 wPair.2
      ⟨acc3.M, acc3.R, band (B.le ul uh) acc3.ok⟩ := rfl

private theorem sd2Nxt2_ok_of_guard {wLo wHi : B}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hw_ord : wLo.mid ≤ wHi.mid)
    (hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true) :
    (sd2Nxt2 wLo wHi).ok = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hyLo_ok, hyLo_inv, hyHi_ok, hyHi_inv⟩ :=
    sd2_piece2_bounds hwLo_ok hwHi_ok hwLo_R hwHi_R hw_ord hg2
  have hyHi'_ok : (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)).ok = true ∧
      B.invV (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)) = true := by
    cases B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
    · rw [bsel_false]; exact ⟨hyHi_ok, hyHi_inv⟩
    · rw [bsel_true]; exact ⟨hyLo_ok, hyLo_inv⟩
  rw [sd2Nxt2_eq, B_hull_ok, B_neg_ok, B_neg_ok, B_div_ok, B_div_ok,
    twoPiRho_ok, hyLo_ok, hyLo_inv, hyHi'_ok.1, hyHi'_ok.2]
  rfl

private theorem sd2Acc3_sound_piece2 {wLo wHi : B} {w : ℝ}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hwLo_w : wLo.mid ≤ w) (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2)
    (hw_gt1 : a1_iso < w) (hw_lt2 : w < a2_iso) :
    Bmem (sd2Acc3 wLo wHi) (S_iso_deriv2_left w) := by
  have hval : S_iso_deriv2_left w = -(2 * Real.pi * rho_iso_real) / Y_ext w := by
    unfold S_iso_deriv2_left
    rw [if_neg (not_lt.mpr hw_gt1.le), if_pos hw_lt2,
      Y_iso_eq_Y_ext hw_gt1.le (by unfold a2_iso at hw_lt2; linarith)]
  rw [hval]
  have hlt_wLo_cA2 : B.lt wLo cA2 = true :=
    lt_true_of_rad_zero hwLo_ok cA2_exact.1 hwLo_R cA2_exact.2.1
      (hwLo_w.trans_lt (hw_lt2.trans_eq cA2_exact.2.2.symm))
  have hlt_cA1_wHi : B.lt cA1 wHi = true :=
    lt_true_of_rad_zero cA1_exact.1 hwHi_ok cA1_exact.2.1 hwHi_R
      ((cA1_exact.2.2.trans_lt hw_gt1).trans_le hw_wHi)
  have hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true := by
    rw [hlt_wLo_cA2, hlt_cA1_wHi]; rfl
  obtain ⟨_, _, _, _, hpLo_mid, hpHi_mid, hpLo_lo, _, _, hpHi_hi, _, _, _, _⟩ :=
    sd2_piece2_bounds hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA1).lower01.mid := by linarith
  have hpHi_half : (B.min wHi cA2).upper01.mid ≤ 1 / 2 := by linarith
  have hpLo_le_w : (B.max wLo cA1).lower01.mid ≤ w := by
    rw [hpLo_mid]; have := max_le hwLo_w hw_gt1.le; linarith
  have hw_le_pHi : w ≤ (B.min wHi cA2).upper01.mid := by
    rw [hpHi_mid]; have := le_min hw_wHi hw_lt2.le; linarith
  have hyLo_mem : Bmem (YValLeft (B.max wLo cA1).lower01) (Y_ext (B.max wLo cA1).lower01.mid) :=
    YValLeft_ext_sound Bmem_mid_of_rad_zero hpLo_3 (hpLo_le_w.trans (hw_wHi.trans hwHi_half))
  have hyHi_mem : Bmem (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01))
      (Y_ext (B.min wHi cA2).upper01.mid) := by
    cases heqP : B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
    · rw [bsel_false]
      exact YValLeft_ext_sound Bmem_mid_of_rad_zero (hpLo_3.trans (hpLo_le_w.trans hw_le_pHi)) hpHi_half
    · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]
      exact hyLo_mem
  have hY_lo : Y_ext (B.max wLo cA1).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext (B.min wHi cA2).upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA1).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have hnum_pos : 0 ≤ 2 * Real.pi * rho_iso_real := by have := rho_iso_gt_one_aux; positivity
  have htwoPiRho_mem : Bmem (B.mul (B.mul B.two B.fastPi) fastRhoIso) (2 * Real.pi * rho_iso_real) :=
    Bmem_mul (Bmem_mul Bmem_two Bmem_fastPi) Bmem_fastRhoIso
  have hnxt2_mem : Bmem (sd2Nxt2 wLo wHi) (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
    rw [sd2Nxt2_eq, neg_div]
    refine Bmem_hull (Bmem_neg (Bmem_div htwoPiRho_mem hyLo_mem))
      (Bmem_neg (Bmem_div htwoPiRho_mem hyHi_mem))
      ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
    · exact div_le_div_of_nonneg_left hnum_pos hYLo_pos hY_lo
    · exact div_le_div_of_nonneg_left hnum_pos hY_pos hY_hi
  have hacc2_ok : (sd2Acc2 wLo wHi).ok = true := by
    unfold sd2Acc2
    rw [hg2, bsel_true]
    exact mergeB_ok_of_right (sd2Nxt2_ok_of_guard hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2)
  have hacc2_mem : Bmem (sd2Acc2 wLo wHi) (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
    unfold sd2Acc2
    rw [hg2, bsel_true]
    exact Bmem_mergeB_right hnxt2_mem
  unfold sd2Acc3
  cases bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
  · rw [bsel_false]; exact hacc2_mem
  · rw [bsel_true]; exact Bmem_mergeB_left hacc2_ok hacc2_mem

private theorem sd2Acc3_sound_piece3 {wLo wHi : B} {w : ℝ}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hwLo_w : wLo.mid ≤ w) (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2)
    (hw_gt2 : a2_iso < w) :
    Bmem (sd2Acc3 wLo wHi) (S_iso_deriv2_left w) := by
  have _ := hwLo_ok
  unfold sd2Acc3
  have hval : S_iso_deriv2_left w = -(2 * Real.pi) / Y_ext w := by
    unfold S_iso_deriv2_left
    rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_lt.mpr hw_gt2.le),
      Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) (hw_wHi.trans hwHi_half)]
  rw [hval]
  have hlt_cA2_wHi : B.lt cA2 wHi = true :=
    lt_true_of_rad_zero cA2_exact.1 hwHi_ok cA2_exact.2.1 hwHi_R
      ((cA2_exact.2.2.trans_lt hw_gt2).trans_le hw_wHi)
  rw [hlt_cA2_wHi, bor_true_left, bsel_true]
  apply Bmem_mergeB_right
  rw [sd2Nxt3_eq]
  obtain ⟨_, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA2_exact.2.1
  rw [cA2_exact.2.2] at hmax_mid
  have hmax_rad : (B.max wLo cA2).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmax_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a2_iso ≤ max wLo.mid a2_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a2_iso ≤ w := max_le hwLo_w hw_gt2.le
  have hpLo_mid : (B.max wLo cA2).lower01.mid = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA2).lbOf = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith)
      (by rw [hlb]; linarith [hw_wHi, hwHi_half]), hlb]
  have hpHi_mid : wHi.upper01.mid = wHi.mid := by
    have hub : wHi.ubOf = wHi.mid := by
      unfold B.ubOf B.rad; rw [hwHi_R]; simp
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith [hw_gt2, hw_wHi])
      (by rw [hub]; linarith), hub]
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA2).lower01.mid := by
    rw [hpLo_mid]; linarith
  have hpLo_le_w : (B.max wLo cA2).lower01.mid ≤ w := by rw [hpLo_mid]; linarith
  have hw_le_pHi : w ≤ wHi.upper01.mid := by rw [hpHi_mid]; exact hw_wHi
  have hpHi_half : wHi.upper01.mid ≤ 1 / 2 := by rw [hpHi_mid]; exact hwHi_half
  have hyLo_mem : Bmem (YValLeft (B.max wLo cA2).lower01) (Y_ext (B.max wLo cA2).lower01.mid) :=
    YValLeft_ext_sound Bmem_mid_of_rad_zero hpLo_3 (hpLo_le_w.trans (hw_wHi.trans hwHi_half))
  have hyHi_mem : Bmem
      (bsel (B.exactEq wHi.upper01 B.half) B.one
        (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
          (YValLeft (B.max wLo cA2).lower01) (YValLeft wHi.upper01)))
      (Y_ext wHi.upper01.mid) := by
    cases heqH : B.exactEq wHi.upper01 B.half
    · rw [bsel_false]
      cases heqP : B.exactEq (B.max wLo cA2).lower01 wHi.upper01
      · rw [bsel_false]
        exact YValLeft_ext_sound Bmem_mid_of_rad_zero (hpLo_3.trans (hpLo_le_w.trans hw_le_pHi)) hpHi_half
      · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]
        exact hyLo_mem
    · rw [bsel_true, B.exactEq_sound heqH Bmem_mid_of_rad_zero Bmem_half]
      have h1 : Y_ext (1 / 2) = 1 := by unfold Y_ext; rw [e_ext_half]; norm_num
      rw [h1]; exact Bmem_one
  have hY_lo : Y_ext (B.max wLo cA2).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext wHi.upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA2).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have htwoPi_mem : Bmem (B.mul B.two B.fastPi) (2 * Real.pi) :=
    Bmem_mul Bmem_two Bmem_fastPi
  rw [neg_div]
  refine Bmem_hull (Bmem_neg (Bmem_div htwoPi_mem hyLo_mem))
    (Bmem_neg (Bmem_div htwoPi_mem hyHi_mem))
    ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
  · exact div_le_div_of_nonneg_left (by positivity) hYLo_pos hY_lo
  · exact div_le_div_of_nonneg_left (by positivity) hY_pos hY_hi

theorem SD2Encl_sound {uLoB uHiB : B} {uLo uHi u : ℝ}
    (hlo : Bmem uLoB uLo) (hhi : Bmem uHiB uHi)
    (hdom : 0 ≤ uLo ∧ uHi ≤ 1) (hu : uLo ≤ u ∧ u ≤ uHi) (hknot : ¬IsIsoKnot u) :
    Bmem (SD2Encl uLoB uHiB) (S_iso_deriv2 u) := by
  rw [SD2Encl_eq]
  dsimp only []
  apply Bmem_and_ok
  intro hokOrd
  obtain ⟨hul_ok_raw, huh_ok_raw⟩ := le_ok_left_right hokOrd
  have hul_ok_base : uLoB.ok = true := (lower01_ok uLoB).symm.trans hul_ok_raw
  have huh_ok_base : uHiB.ok = true := (upper01_ok uHiB).symm.trans huh_ok_raw
  obtain ⟨_, _, _, _, hul0, hul_le, _, _⟩ :=
    B.lower01_upper01_spec (hlo hul_ok_base) hdom.1 (hu.1.trans (hu.2.trans hdom.2))
  obtain ⟨_, _, _, _, _, _, huh_ge, huh1⟩ :=
    B.lower01_upper01_spec (hhi huh_ok_base) (hdom.1.trans (hu.1.trans hu.2)) hdom.2
  have hwPair := sd2_wPair_spec hul_ok_raw huh_ok_raw (lower01_R uLoB) (upper01_R uHiB) hul0
    (hul_le.trans hu.1) (hu.2.trans huh_ge) huh1
  generalize hwPair_def : bsel (B.le uHiB.upper01 B.half) (uLoB.lower01, uHiB.upper01)
      (bsel (B.le B.half uLoB.lower01)
        ((B.sub B.one uHiB.upper01).lower01, (B.sub B.one uLoB.lower01).upper01)
        ((B.min uLoB.lower01 (B.sub B.one uHiB.upper01).lower01).lower01, B.half)) = wp
    at hwPair ⊢
  clear hwPair_def
  rcases wp with ⟨wLo, wHi⟩
  dsimp only [] at hwPair ⊢
  obtain ⟨hwLo_ok, hwHi_ok, hwLo_R, hwHi_R, _, hwLo_w, hw_wHi, hwHi_half⟩ := hwPair
  let w : ℝ := if u ≤ 1 / 2 then u else 1 - u
  change wLo.mid ≤ w at hwLo_w
  change w ≤ wHi.mid at hw_wHi
  have hsd2_eq : S_iso_deriv2 u = S_iso_deriv2_left w := by
    unfold S_iso_deriv2; dsimp [w]; split_ifs <;> rfl
  rw [hsd2_eq]
  have hne1 : u ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : u ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : u ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : u ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  have hw_ne1 : w ≠ a1_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne1 heq
    · exact hne4 (by linarith)
  have hw_ne2 : w ≠ a2_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne2 heq
    · exact hne3 (by linarith)
  rcases lt_trichotomy w a1_iso with hw_lt1 | hw_eq1 | hw_gt1
  · have hval : S_iso_deriv2_left w = 0 := by unfold S_iso_deriv2_left; rw [if_pos hw_lt1]
    rw [hval]
    have hlt_wLo_cA1 : B.lt wLo cA1 = true :=
      lt_true_of_rad_zero hwLo_ok cA1_exact.1 hwLo_R cA1_exact.2.1
        (hwLo_w.trans_lt (hw_lt1.trans_eq cA1_exact.2.2.symm))
    have hacc1_ok : (sd2Acc1 wLo wHi).ok = true := by
      unfold sd2Acc1; rw [hlt_wLo_cA1, bor_true_left, bsel_true]; rfl
    have hacc1_mem : Bmem (sd2Acc1 wLo wHi) 0 := by
      unfold sd2Acc1; rw [hlt_wLo_cA1, bor_true_left, bsel_true]
      exact Bmem_mergeB_right Bmem_zero
    have hacc2 : (sd2Acc2 wLo wHi).ok = true ∧ Bmem (sd2Acc2 wLo wHi) 0 := by
      unfold sd2Acc2
      cases hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
          (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2)))
      · rw [bsel_false]; exact ⟨hacc1_ok, hacc1_mem⟩
      · rw [bsel_true]
        exact ⟨mergeB_ok_of_right (sd2Nxt2_ok_of_guard hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2),
          Bmem_mergeB_left hacc1_ok hacc1_mem⟩
    unfold sd2Acc3
    cases bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
    · rw [bsel_false]; exact hacc2.2
    · rw [bsel_true]; exact Bmem_mergeB_left hacc2.1 hacc2.2
  · exact absurd hw_eq1 hw_ne1
  · rcases lt_trichotomy w a2_iso with hw_lt2 | hw_eq2 | hw_gt2
    · exact sd2Acc3_sound_piece2 hwLo_ok hwHi_ok hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt1 hw_lt2
    · exact absurd hw_eq2 hw_ne2
    · exact sd2Acc3_sound_piece3 hwLo_ok hwHi_ok hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt2

/-- Lemma 4.1(4): `C^{1,1}` quadratic Taylor lower bound across finite knot sets. -/
theorem c11_taylor_lower {H H' H'' : ℝ → ℝ} {K : Finset ℝ} {cA cB L2 : ℝ}
    (hc : cA ≤ cB)
    (hC1 : ∀ x ∈ Set.Icc cA cB, HasDerivWithinAt H (H' x) (Set.Icc cA cB) x)
    (hH'_cont : ContinuousOn H' (Set.Icc cA cB))
    (hC2 : ∀ x ∈ Set.Ioo cA cB, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x) :
    let cM := (cA + cB) / 2
    ∀ c ∈ Set.Icc cA cB,
      H cM + H' cM * (c - cM) + (L2 / 2) * (c - cM) ^ 2 ≤ H c := by
  intro cM c hc_mem
  have hcM_mem : cM ∈ Set.Icc cA cB := ⟨by dsimp [cM]; linarith, by dsimp [cM]; linarith⟩
  have hH_cont : ContinuousOn H (Set.Icc cA cB) :=
    fun x hx => (hC1 x hx).continuousWithinAt
  have hH_deriv : ∀ x ∈ Set.Ioo cA cB, HasDerivAt H (H' x) x :=
    fun x hx => (hC1 x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let g' : ℝ → ℝ := fun x => H' x - (H' cM + L2 * (x - cM))
  have hg'_cont : ContinuousOn g' (Set.Icc cA cB) :=
    hH'_cont.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hg'_mono : MonotoneOn g' (Set.Icc cA cB) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset K hg'_cont ?_
    intro x hx hxK
    obtain ⟨hd, hL2⟩ := hC2 x hx hxK
    refine ⟨H'' x - L2, ?_, sub_nonneg.mpr hL2⟩
    have hp : HasDerivAt (fun x => H' cM + L2 * (x - cM)) L2 x :=
      ((hasDerivAt_const x (H' cM)).add (((hasDerivAt_id x).sub_const cM).const_mul L2)).congr_deriv (by ring)
    exact hd.sub hp
  have hg'_cM : g' cM = 0 := by dsimp [g']; ring
  let g : ℝ → ℝ := fun x => H x - (H cM + H' cM * (x - cM) + (L2 / 2) * (x - cM) ^ 2)
  have hg_cM : g cM = 0 := by dsimp [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc cA cB) :=
    hH_cont.sub
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hg_deriv : ∀ x ∈ Set.Ioo cA cB, HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => y - cM) 1 x := (hasDerivAt_id x).sub_const cM
    have h2 : HasDerivAt (fun y => H cM + H' cM * (y - cM) + (L2 / 2) * (y - cM) ^ 2)
        (H' cM + L2 * (x - cM)) x :=
      (((hasDerivAt_const x (H cM)).add (h1.const_mul (H' cM))).add
        ((h1.pow 2).const_mul (L2 / 2))).congr_deriv (by ring)
    exact (hH_deriv x hx).sub h2
  suffices h0 : 0 ≤ g c by
    dsimp [g] at h0; linarith
  rcases le_total cM c with hle | hle
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.mono (Set.Icc_subset_Icc hcM_mem.1 hc_mem.2))
      (fun x hx _ => by
        have hxIoo : x ∈ Set.Ioo cA cB := ⟨lt_of_le_of_lt hcM_mem.1 hx.1, lt_of_lt_of_le hx.2 hc_mem.2⟩
        refine ⟨g' x, hg_deriv x hxIoo, ?_⟩
        rw [← hg'_cM]
        exact hg'_mono hcM_mem ⟨hxIoo.1.le, hxIoo.2.le⟩ hx.1.le)
    linarith
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.neg.mono (Set.Icc_subset_Icc hc_mem.1 hcM_mem.2))
      (fun x hx _ => by
        have hxIoo : x ∈ Set.Ioo cA cB := ⟨lt_of_le_of_lt hc_mem.1 hx.1, lt_of_lt_of_le hx.2 hcM_mem.2⟩
        refine ⟨-g' x, (hg_deriv x hxIoo).neg, ?_⟩
        have hle' := hg'_mono ⟨hxIoo.1.le, hxIoo.2.le⟩ hcM_mem hx.2.le
        linarith)
    simp only [Pi.neg_apply] at h
    linarith

end

end YuHalf.Profile

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Check3Eval`: Check 3 Pure-Core Verifier (`n ≤ 3` Base Cases & `n = 4` `b₄` Bound)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` and `YuHalf.Cert.ProfileEval` only — zero Mathlib imports,
zero external data). Implements `check3All : Bool`, matching `run_check3()` in
`refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 1475–1611):
* **3a (`checkMono3Base`)**: Enumerates all 256 truth tables `mask < 256` on `{0, 1}³`, verifies
  exact counts (`2` constants, `3` dictators, `15` strict non-constant non-dictators), and for each of
  the 15 strict functions certifies `√(y(d) · z(d)) - S_iso(k / 8) ≥ 2221670 / 100000000 > 0`
  uniformly across all 64 contiguous rational intervals partitioning `d ∈ [0, 1/20]`.
* **3b (`checkMono4B4`)**: Enumerates all monotone truth tables on `{0, 1}⁴` as pairs `(lo8, hi8)` of
  monotone `{0, 1}³` truth tables with `lo8 ≤ hi8` bitwise (verifying count `= 168`), and checks
  `∑_{b=0}^3 Inf_b(h) ≤ b₄(2 E[h] - 1)` (scaled by `8`, i.e., `totDiff ≤ min(12, 18 - |2 k4 - 16|, 4 min(k4, 16 - k4))`).
-/

namespace YuHalf.Cert.Check3Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval

/-! ## Bitwise Truth-Table Helpers on `{0, 1}³` and `{0, 1}⁴` -/

def bitAt (mask x : Nat) : Nat :=
  Nat.land (Nat.shiftRight mask x) 1

def popcount3Bits (v : Nat) : Nat :=
  Nat.add (Nat.land v 1)
    (Nat.add (Nat.land (Nat.shiftRight v 1) 1) (Nat.land (Nat.shiftRight v 2) 1))

def checkMono3Pair (mask u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let okUV :=
      bsel (Nat.beq (Nat.land u v) u)
        (bsel (Nat.blt (bitAt mask v) (bitAt mask u)) false true)
        true
    band okUV (checkMono3Pair mask u v)

def checkMono3Row (mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 => band (checkMono3Pair mask u 8) (checkMono3Row mask u)

/-- `true` iff `mask < 256` defines a monotone Boolean function on `{0, 1}³`. -/
def isMono3 (mask : Nat) : Bool :=
  checkMono3Row mask 8

def popcount8Loop (mask : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => Nat.add (bitAt mask x) (popcount8Loop mask x)

def popcount8 (mask : Nat) : Nat :=
  popcount8Loop mask 8

def isDict3 (mask : Nat) : Bool :=
  bor (Nat.beq mask 0xAA) (bor (Nat.beq mask 0xCC) (Nat.beq mask 0xF0))

def dualMaskLoop (mask : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 =>
    let b := Nat.sub 1 (bitAt mask (Nat.sub 7 x))
    Nat.add (Nat.shiftLeft b x) (dualMaskLoop mask x)

def dualMask3 (mask : Nat) : Nat :=
  dualMaskLoop mask 8

/-! ## Cancellation-Free Vertex Evaluator `G((T_ρ f)(x)) / s(d)` on `d_iv ⊆ [0, 1/20]` -/

def countDiffLoop (mask bx x : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, acc => acc
  | y + 1, (c1, c2, c3) =>
    let acc' :=
      bsel (Nat.beq (bitAt mask y) bx) (c1, c2, c3)
        (let hd := popcount3Bits (Nat.xor x y)
         bsel (Nat.beq hd 1) (Nat.add c1 1, c2, c3)
           (bsel (Nat.beq hd 2) (c1, Nat.add c2 1, c3)
             (bsel (Nat.beq hd 3) (c1, c2, Nat.add c3 1) (c1, c2, c3))))
    countDiffLoop mask bx x y acc'

def evalGVertexOverS (mask x : Nat) (dIv : B) : B :=
  let bx := bitAt mask x
  let (c1, c2, c3) := countDiffLoop mask bx x 8 (0, 0, 0)
  let om := B.sub B.one dIv
  let bc1 := B.ofInt (Int.ofNat c1)
  let bc2 := B.ofInt (Int.ofNat c2)
  let bc3 := B.ofInt (Int.ofNat c3)
  let q := B.add (B.mul bc1 (B.sq om))
    (B.add (B.mul bc2 (B.mul dIv om)) (B.mul bc3 (B.sq dIv)))
  let sd := B.sqrtNonneg dIv
  let sDen := B.mul B.two (B.sub B.one (B.div sd (B.add B.one (B.sqrt om))))
  bsel (Nat.beq bx 1)
    (bsel (Nat.blt 0 c1)
      (let sqQ := B.sqrt q
       let tArg := B.mul sd sqQ
       B.div (B.mul sqQ (gtildeVal tArg)) sDen)
      (let q2 := B.add (B.mul bc2 om) (B.mul bc3 dIv)
       let sqQ2 := B.sqrtNonneg q2
       B.div (B.mul (B.mul sd sqQ2) (gtildeVal (B.mul dIv sqQ2))) sDen))
    (let tArg := B.sqrtNonneg (B.mul dIv q)
     B.div (B.mul (B.mul sd q) (B.sub fourL (B.mul tArg (psiVal tArg)))) sDen)

def sumVerticesLoop (mask : Nat) (dIv : B) : Nat → B → B
  | 0, acc => acc
  | x + 1, acc => sumVerticesLoop mask dIv x (B.add acc (evalGVertexOverS mask x dIv))

def avgGOverS (mask : Nat) (dIv : B) : B :=
  B.div (sumVerticesLoop mask dIv 8 B.zero) B.eight

/-! ## 3a. All 64 Contiguous `d`-Intervals in `[0, 1/20]` (`[0, 160/3200]`) -/

def dIntervalAt (idx : Nat) : B :=
  bsel (Nat.blt idx 16)
    (B.hull (B.ofRat (Int.ofNat idx) 3200) (B.ofRat (Int.ofNat (Nat.add idx 1)) 3200))
    (let j := Nat.sub idx 16
     let lo := Nat.add 16 (Nat.mul 3 j)
     let hi := Nat.add 16 (Nat.mul 3 (Nat.add j 1))
     B.hull (B.ofRat (Int.ofNat lo) 3200) (B.ofRat (Int.ofNat hi) 3200))

def minStrictMargin : B := B.ofRat 2221670 100000000

def checkStrictMaskLoop (mask dualM : Nat) (sc : B) : Nat → Bool
  | 0 => true
  | idx + 1 =>
    let dIv := dIntervalAt idx
    let yIv := avgGOverS mask dIv
    let zIv := avgGOverS dualM dIv
    let gap := B.sub (B.sqrt (B.mul yIv zIv)) sc
    band (B.le minStrictMargin gap) (checkStrictMaskLoop mask dualM sc idx)

def collectMono3Loop : Nat → List Nat → List Nat
  | 0, acc => acc
  | m + 1, acc =>
    collectMono3Loop m (bsel (isMono3 m) (m :: acc) acc)

def mono3List : List Nat := collectMono3Loop 256 []

def checkMono3List : List Nat → Nat → Nat → Nat → Bool
  | [], nC, nD, nS =>
    band (Nat.beq nC 2) (band (Nat.beq nD 3) (Nat.beq nS 15))
  | mask :: rest, nC, nD, nS =>
    let k := popcount8 mask
    bsel (bor (Nat.beq k 0) (Nat.beq k 8))
      (checkMono3List rest (Nat.add nC 1) nD nS)
      (bsel (isDict3 mask)
        (checkMono3List rest nC (Nat.add nD 1) nS)
        (let sc := SValPt (B.ofRat (Int.ofNat k) 8)
         let dualM := dualMask3 mask
         band (checkStrictMaskLoop mask dualM sc 64)
           (checkMono3List rest nC nD (Nat.add nS 1))))

def checkMono3Base : Bool :=
  band (Nat.beq mono3List.length 20) (checkMono3List mono3List 0 0 0)

/-! ## 3b. All 168 Monotone `n = 4` Truth Tables for `b₄` Influence Bound -/

def totDiff3 (mask : Nat) : Nat :=
  let d0 := popcount8 (Nat.xor (Nat.land mask 0x55) (Nat.land (Nat.shiftRight mask 1) 0x55))
  let d1 := popcount8 (Nat.xor (Nat.land mask 0x33) (Nat.land (Nat.shiftRight mask 2) 0x33))
  let d2 := popcount8 (Nat.xor (Nat.land mask 0x0F) (Nat.land (Nat.shiftRight mask 4) 0x0F))
  Nat.add d0 (Nat.add d1 d2)

def b4Bound32 (k4 : Nat) : Nat :=
  let twoK := Nat.mul 2 k4
  let absDiff := Nat.add (Nat.sub twoK 16) (Nat.sub 16 twoK)
  let bMid := Nat.sub 18 absDiff
  let bEnd := Nat.mul 4 (B.natMin k4 (Nat.sub 16 k4))
  B.natMin 12 (B.natMin bMid bEnd)

def checkMono4Inner (lo8 kLo dLo : Nat) : List Nat → Nat → Bool × Nat
  | [], cnt => (true, cnt)
  | hi8 :: rest, cnt =>
    bsel (Nat.beq (Nat.land lo8 hi8) lo8)
      (let kHi := popcount8 hi8
       let dHi := totDiff3 hi8
       let d3 := Nat.sub kHi kLo
       let tot := Nat.add (Nat.add dLo dHi) d3
       let bnd := b4Bound32 (Nat.add kLo kHi)
       let okHere := bsel (Nat.blt bnd tot) false true
       let (okRest, cnt') := checkMono4Inner lo8 kLo dLo rest (Nat.add cnt 1)
       (band okHere okRest, cnt'))
      (checkMono4Inner lo8 kLo dLo rest cnt)

def checkMono4Outer (allM3 : List Nat) : List Nat → Nat → Bool
  | [], cnt => Nat.beq cnt 168
  | lo8 :: rest, cnt =>
    let (okRow, cnt') := checkMono4Inner lo8 (popcount8 lo8) (totDiff3 lo8) allM3 cnt
    band okRow (checkMono4Outer allM3 rest cnt')

def checkMono4B4 : Bool :=
  checkMono4Outer mono3List mono3List 0

/-- Master Check 3 certificate predicate (`n ≤ 3` base cases + `n = 4` `b₄` bound). -/
def check3All : Bool :=
  band checkMono3Base checkMono4B4

theorem check3All_true : check3All = true := by decide +kernel

end YuHalf.Cert.Check3Eval


